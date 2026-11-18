import Specimen.MExp
import Specimen.Schedules
import Specimen.Debug
import Specimen.EnumAny
import Lean.Elab.Command

/-!
# Total checkers

Under `specimen.emitTotal`, a derived checker `W` whose schedules only match on what is bound, check
decidable premises, and call checkers of its own block, on smaller inputs, also gets a **total**
worker: `W.dec : inputs → Bool`, with no fuel and no size, whose termination Lean checks. Its law
`W.dec_iff : W.dec ins = true ↔ R ins` makes it a decision procedure, and a `Decidable` instance
carries it. Every other checker keeps only its fuelled worker.

`W.dec` is one disjunct per constructor, in the relation's order: the constructor's schedule, with
`match … | _ => false` for a match, `if _ : P then … else false` for a check, and `V.dec args && …`
for a call. Its termination argument is found beforehand, from the calls' arguments
(`structuralCerts`): an input of each worker that every call, in the block, passes a strict subterm of
at the callee's. Lean only checks it, so the cost is predictable.

The law is proved by a recursive theorem rather than by `W.dec`'s functional induction: Lean's
`mutual_induct` for a structural block whose calls sit under a `match` in a non-tail position (each
disjunct but the last) has free variables. Each direction is a fixed script read off the schedule:
(→) splits the disjunct's matches and checks, the impossible branches by `contradiction`, and applies
the constructor; (←) takes the constructor's disjunct and discharges its steps by its premises.

The definitions, laws and instances of a block are elaborated as one transaction: if any part fails
the environment and messages are restored, and the block keeps only its fuelled workers.
-/

open Lean Meta Elab Term Command

namespace Specimen.DeriveTotal

open Schedules MExp

/-- The total worker of the fuelled worker `w`, and its law: `w.dec` for a checker, `w.any` for an
    enumerator. -/
def totalName (w : Name) (enum : Bool) : Name := if enum then w ++ `any else w ++ `dec
def lawName (w : Name) (enum : Bool) : Name := if enum then w ++ `any_iff else w ++ `dec_iff

/-- A constructor's schedule: its steps, their calls named by worker, and (an enumerator's) the
    outputs its conclusion produces. -/
structure Rule where
  ctor : Name
  steps : List ScheduleStep
  outs : List ConstructorExpr
  deriving Inhabited

/-- A checker or enumerator of a block, as the total worker reads it. -/
structure Member where
  key : SpecKey
  /-- The fuelled worker's name; its calls name the block's other workers this way. -/
  worker : Name
  enum : Bool
  /-- The schedule's names for the relation's arguments, its inputs, and its outputs with their types. -/
  args : List Name
  inputs : List Name
  outputs : List (Name × Term)
  /-- The inputs' binders, and whether each input's type is recursive (structural recursion on it
      is possible). -/
  binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  recInputs : List Bool
  /-- The inputs that are type parameters. -/
  types : List Name
  /-- Each constructor's schedule, in the relation's constructor order. -/
  rules : List Rule
  deriving Inhabited

/-- Why `step` keeps its worker fuelled, if it does. `block` is the workers that may get total ones,
    each with whether it is an enumerator. -/
def unsupported (block : List (Name × Bool)) : ScheduleStep → Option String
  | .Match .. | .Check (.NonRec _) _ => none
  | .Check (.Rec f _) true | .Check (.MutRec f _) true =>
    if block.contains (f, false) then none else some s!"calls {f}, which has no total worker"
  | .Check _ false => some "a negated recursive check"
  | .SuchThat _ (.Rec f _) .Enumerator | .SuchThat _ (.MutRec f _) .Enumerator =>
    if block.contains (f, true) then none else some s!"searches with {f}, which has no total worker"
  | .SuchThat [_] (.NonRec _) .Enumerator => none
  | .SuchThat vs _ _ => some s!"chooses {vs.map (·.1)}"
  | .Unconstrained v .. => some s!"chooses {v}"

/-- The variables a pattern binds, each with how many constructors deep. A nullary constructor written
    as a name binds nothing. -/
partial def patDepths (env : Environment) : Pattern → Nat → List (Name × Nat)
  | .UnknownPattern u, d => if env.isConstructor u then [] else [(u, d)]
  | .CtorPattern _ args, d => args.flatMap (patDepths env · (d + 1))
  | .LitPattern _, _ => []

/-- The caller's input an argument is built from, and how many constructors below it it is: a
    variable's depth, less one for each constructor the argument adds around it (`y :: rest`, from
    `x :: y :: rest`, is one below). Arguments mentioning no variable (types, literals) are passed
    over; one mentioning two inputs has none. -/
partial def argOrigin (orig : Std.HashMap Name (Nat × Nat)) (types : List Name) :
    ConstructorExpr → Option (Nat × Int)
  | .Unknown v => orig[v]?.map fun (i, d) => (i, (d : Int))
  | .Ctor _ args =>
    -- a constructor's type arguments (the relation's type parameters) are not parts of the value
    let os := (args.filter fun a => (varsInConstructorExpr a).any (!types.contains ·)).map
      (argOrigin orig types)
    match os with
    | [] => none
    | o :: rest =>
      if os.all Option.isSome then
        let (i, d) := o.get!
        if rest.all (fun o' => o'.get!.1 == i) then
          some (i, (os.map fun o' => o'.get!.2).foldl min d - 1)
        else none
      else none
  | _ => none

/-- A rule's calls: the callee, and for each of its arguments the caller's input it is a part of, and
    how many constructors below it (`0`: the input itself), if it is one. -/
def ruleCalls (env : Environment) (inputs types : List Name) (steps : List ScheduleStep) :
    List (Name × List (Option (Nat × Int))) := Id.run do
  let mut orig : Std.HashMap Name (Nat × Nat) := {}
  for (x, i) in inputs.zipIdx do orig := orig.insert x (i, 0)
  let mut calls := []
  for step in steps do
    match step with
    | .Match _ s p =>
      if let some (i, d) := orig[s]? then
        for (v, k) in patDepths env p 0 do orig := orig.insert v (i, d + k)
    | .Check (.Rec f args) _ | .Check (.MutRec f args) _
    | .SuchThat _ (.Rec f args) _ | .SuchThat _ (.MutRec f args) _ =>
      calls := calls ++ [(f, args.map (argOrigin orig types))]
    | _ => pure ()
  return calls

/-- Structural certificates for a block, at most `limit`: a decreasing input for each member such that
    every call passes, at the callee's, a strict subterm of the caller's. `none` for a block without
    calls, which needs none. -/
def structuralCerts (env : Environment) (ms : Array Member) (limit : Nat := 16) :
    Option (List (Array Nat)) := Id.run do
  let calls := ms.map fun m => m.rules.flatMap fun r => ruleCalls env m.inputs m.types r.steps
  if calls.all (·.isEmpty) then return none
  let idx (w : Name) : Option Nat := ms.findIdx? (·.worker == w)
  let decreases (pf : Nat) (pg : Nat) (args : List (Option (Nat × Int))) : Bool :=
    match args[pg]? with
    | some (some (i, d)) => i == pf && d ≥ 1
    | _ => false
  -- Each member's candidates: the inputs its own calls decrease.
  let cands : Array (List Nat) := ms.mapIdx fun f m =>
    (List.range m.inputs.length).filter fun p =>
      calls[f]!.all fun (g, args) => idx g != some f || decreases p p args
  let mut out : List (Array Nat) := []
  let mut partials : List (Array Nat) := [#[]]
  for f in [:ms.size] do
    partials := partials.flatMap fun acc => cands[f]!.map acc.push
    partials := partials.take 256
  for asg in partials do
    let ok := (List.range ms.size).all fun f =>
      calls[f]!.all fun (g, args) => match idx g with
        | some gi => decreases asg[f]! asg[gi]! args
        | none => true
    if ok then out := out ++ [asg]
    if out.length ≥ limit then break
  return some out

def ctorTerm (e : ConstructorExpr) : TermElabM Term := do
  let (stx, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit e) .Checker).run #[]
  return stx

def hypTerm : HypothesisExpr → TermElabM Term
  | (``Eq, [a, b]) => do `($(← ctorTerm a) = $(← ctorTerm b))
  | (n, args) => do
    let as ← args.toArray.mapM ctorTerm
    `(@$(mkIdent n) $as*)

/-- `fun (v : T) … => body` over a search's variables. -/
def lams (vs : List (Name × Option ConstructorExpr)) (body : Term) : TermElabM Term := do
  let mut t := body
  for (v, ty) in vs.reverse do
    t ← match ty with
      | some ty => do `(fun ($(mkIdent v) : $(← ctorTerm ty)) => $t)
      | none => `(fun $(mkIdent v):ident => $t)
  return t

/-- A constructor's disjunct; `kont` is an enumerator's continuation. -/
def ruleBody (env : Environment) (enum : Bool) (kont : Ident) (r : Rule) : TermElabM Term := do
  let mut body ← if enum then do
      let os ← r.outs.toArray.mapM fun e => do
        let (stx, _) ← (mexpToTSyntax (constructorExprToMExp .allowImplicit e) .Checker).run #[]
        pure stx
      `($kont $os*)
    else `(true)
  for step in r.steps.reverse do
    body ← match step with
      | .Match explicit s p => do
        let lhs ← compilePattern explicit p
        if irrefutableErased env p then `(match $(mkIdent s):ident with | $lhs => $body)
        else `(match $(mkIdent s):ident with | $lhs => $body | _ => false)
      | .Check (.NonRec hyp) pol => do
        let h ← hypTerm hyp
        if pol then `(if _ : $h then $body else false) else `(if _ : $h then false else $body)
      | .Check (.Rec f args) _ | .Check (.MutRec f args) _ => do
        let as ← args.toArray.mapM ctorTerm
        `($(mkIdent (totalName f false)) $as* && $body)
      | .SuchThat vs (.Rec f args) _ | .SuchThat vs (.MutRec f args) _ => do
        let as ← args.toArray.mapM ctorTerm
        `($(mkIdent (totalName f true)) $as* $(← lams vs body))
      | .SuchThat vs (.NonRec hyp) _ => do
        `(@Specimen.EnumAny.any _ $(← lams vs (← hypTerm hyp)) _ $(← lams vs body))
      | _ => throwError "DeriveTotal: unsupported step"
  return body

/-- (→) for one disjunct, `h` its hypothesis: split it, then apply the constructor (an enumerator's
    conclusion outputs read off `h`, the continuation's acceptance). -/
def fwdScript (enum : Bool) (r : Rule) : TermElabM (TSyntax `tactic) := do
  let mut ts : Array (TSyntax `tactic) := #[]
  for step in r.steps do
    match step with
    | .Match .. | .Check (.NonRec _) _ =>
      ts := ts.push (← `(tactic| (try split at h) <;> try contradiction))
    | .Check (.Rec f _) _ | .Check (.MutRec f _) _ =>
      ts := ts.push (← `(tactic| obtain ⟨hr, h⟩ := (Bool.and_eq_true _ _).mp h))
      ts := ts.push (← `(tactic| rw [$(mkIdent (lawName f false)):ident] at hr))
    | .SuchThat vs src _ =>
      let law := match src with
        | .Rec f _ | .MutRec f _ => mkIdent (lawName f true)
        | .NonRec _ => mkIdent ``Specimen.EnumAny.any_iff
      ts := ts.push (← `(tactic| rw [$law:ident] at h))
      for (v, _) in vs do
        ts := ts.push (← `(tactic| obtain ⟨$(mkIdent v):ident, h⟩ := h))
      ts := ts.push (← `(tactic| obtain ⟨hr, h⟩ := h))
      ts := ts.push (← `(tactic| try dsimp only at h))
    | .Unconstrained .. => throwError "DeriveTotal: unsupported step"
  ts := ts.push (← `(tactic| subst_vars))
  if enum then
    let holes ← r.outs.toArray.mapM fun _ => `(_)
    ts := ts.push (← `(tactic| refine ⟨$[$holes],*, ?_, h⟩))
  ts := ts.push (← `(tactic| apply $(mkIdent r.ctor) <;> first | assumption | rfl))
  let gs ← ts.mapM fun t => `(tactic| all_goals $t:tactic)
  `(tactic| ($[$gs]*))

/-- (←) for one constructor, its disjunct chosen: discharge its steps by the constructor's premises
    (an enumerator's final step, the continuation, by `hk`). -/
def bwdScript (enum : Bool) (r : Rule) : TermElabM (TSyntax `tactic) := do
  let mut ts : Array (TSyntax `tactic) := #[]
  for step in r.steps do
    ts := ts.push (← `(tactic| try dsimp only))
    match step with
    | .Match .. => pure ()
    | .Check (.NonRec _) _ =>
      ts := ts.push (← `(tactic| split <;> try contradiction))
    | .Check (.Rec f _) _ | .Check (.MutRec f _) _ =>
      ts := ts.push (← `(tactic|
        refine (Bool.and_eq_true _ _).mpr ⟨by rw [$(mkIdent (lawName f false)):ident]; assumption, ?_⟩))
    | .SuchThat vs src _ =>
      let law := match src with
        | .Rec f _ | .MutRec f _ => mkIdent (lawName f true)
        | .NonRec _ => mkIdent ``Specimen.EnumAny.any_iff
      ts := ts.push (← `(tactic| rw [$law:ident]))
      let holes ← vs.toArray.mapM fun _ => `(_)
      ts := ts.push (← `(tactic| refine ⟨$[$holes],*, by assumption, ?_⟩))
      ts := ts.push (← `(tactic| try dsimp only))
    | .Unconstrained .. => throwError "DeriveTotal: unsupported step"
  ts := ts.push (← `(tactic| try dsimp only))
  if enum then
    ts := ts.push (← `(tactic| exact hk))
  else
    ts := ts.push (← `(tactic| rfl))
  let gs ← ts.mapM fun t => `(tactic| all_goals $t:tactic)
  `(tactic| ($[$gs]*))

/-- The `i`th of `n` left-nested disjuncts (`((d₀ ∨ d₁) ∨ d₂) …`), as a term with a hole. -/
partial def disjPath (i n : Nat) : TermElabM Term := do
  if n ≤ 1 then `(?_)
  else if i == n - 1 then `(Or.inr ?_)
  else `(Or.inl $(← disjPath i (n - 1)))

/-- The constructors an expression names. -/
partial def exprCtors : ConstructorExpr → List Name
  | .Ctor c args => c :: args.flatMap exprCtors
  | .TyCtor _ args | .FuncApp _ args => args.flatMap exprCtors
  | _ => []

/-- The constructors a pattern names. -/
partial def patCtors : Pattern → List Name
  | .UnknownPattern u => [u]
  | .CtorPattern c args => c :: args.flatMap patCtors
  | .LitPattern _ => []

/-- The block's definitions, laws and instances, with the certificate `cert` (structural, or `wf`). -/
def blockCmds (env : Environment) (ms : Array Member) (cert : Option (Array Nat)) (wf : Bool := false) :
    TermElabM (Array (TSyntax `command)) := do
  let mut defs : Array (TSyntax `command) := #[]
  let mut laws : Array (TSyntax `command) := #[]
  let mut insts : Array (TSyntax `command) := #[]
  -- the constructors' `sizeOf` equations, for the termination proofs
  let mut specs : Array Ident := #[]
  for m in ms do
    for r in m.rules do
      for step in r.steps do
        let cs := match step with
          | .Match _ _ p => patCtors p
          | .Check (.Rec _ args) _ | .Check (.MutRec _ args) _
          | .SuchThat _ (.Rec _ args) _ | .SuchThat _ (.MutRec _ args) _ => args.flatMap exprCtors
          | _ => []
        for c in cs do
          let n := c ++ `sizeOf_spec
          if env.contains n && !specs.any (·.getId == n) then specs := specs.push (mkIdent n)
  let kont := mkIdent `kont
  for h : f in [:ms.size] do
    let m := ms[f]
    let w := mkIdent (totalName m.worker m.enum)
    let ins : Array Term := m.inputs.toArray.map fun n => mkIdent n
    let args : Array Term := m.args.toArray.map fun n => mkIdent n
    let outs : Array Term := m.outputs.toArray.map fun (n, _) => mkIdent n
    -- an enumerator's continuation
    let mut kty : Term ← `(Bool)
    for (_, ty) in m.outputs.reverse do kty ← `($ty → $kty)
    let kb ← `(Lean.Parser.Term.bracketedBinderF| ($kont : $kty))
    let bs := if m.enum then m.binders.push kb else m.binders
    let call : Term ← if m.enum then `($w $ins* $kont) else `($w $ins*)
    let n := m.rules.length
    let mut disj : Term ← `(false)
    for h : i in [:n] do
      let d ← ruleBody env m.enum kont m.rules[i]
      disj ← if i == 0 then `(($d)) else `($disj || ($d))
    let rel := mkIdent m.key.inductiveName
    let eqDef := mkIdent (totalName m.worker m.enum ++ `eq_def)
    -- (→): split the disjunction, then each disjunct
    -- (the disjunctions are `hd`, the disjunct `h`: a `split at h` can reorder the context, and the
    -- leaves' `h` must not find a shadowed disjunction)
    let mut fwd : TSyntax `tactic ← fwdScript m.enum m.rules[0]!
    for h : i in [1:n] do
      let t ← fwdScript m.enum m.rules[i]
      fwd ← if i == 1 then `(tactic| exact Or.elim hd (fun h => by $fwd:tactic) (fun h => by $t:tactic))
        else `(tactic| exact Or.elim hd (fun hd => by $fwd:tactic) (fun h => by $t:tactic))
    -- (←): each constructor, its disjunct
    let mut nexts : Array (TSyntax `tactic) := #[]
    for h : i in [:n] do
      let path ← disjPath i n
      let t ← bwdScript m.enum m.rules[i]
      nexts := nexts.push (← `(tactic| next => (refine $path; $t:tactic)))
    let lawId := mkIdent (lawName m.worker m.enum)
    let stmt ← if m.enum then do
        let mut rhs : Term ← `(@$rel $args* ∧ $kont $outs* = true)
        for (o, ty) in m.outputs.reverse do rhs ← `(Exists fun ($(mkIdent o) : $ty) => $rhs)
        `($call = true ↔ $rhs)
      else `($call = true ↔ @$rel $args*)
    let bwd ← if m.enum then
        let mut ts : Array (TSyntax `tactic) := #[]
        for (o, _) in m.outputs do ts := ts.push (← `(tactic| obtain ⟨$(mkIdent o):ident, h⟩ := h))
        `(tactic| ($[$ts]* ; obtain ⟨hr, hk⟩ := h; cases hr; $[$nexts]*))
      else `(tactic| (cases h; $[$nexts]*))
    let split ← if n == 1 then `(tactic| refine ⟨fun h => ?_, fun h => ?_⟩)
      else `(tactic| refine ⟨fun hd => ?_, fun h => ?_⟩)
    let proof ← `(tacticSeq|
      rw [$eqDef:ident]
      try simp only [Bool.or_eq_true]
      $split:tactic
      next => $fwd:tactic
      next => $bwd:tactic)
    match cert with
    | some c =>
      let x := mkIdent m.inputs[c[f]!]!
      defs := defs.push (← if wf then
          `(command| def $w:ident $bs* : Bool := $disj
              termination_by sizeOf $x:ident
              decreasing_by all_goals first | (simp_all only [$[$specs:ident],*]; omega) | decreasing_tactic)
        else `(command| def $w:ident $bs* : Bool := $disj termination_by structural $x:ident))
      laws := laws.push (← `(command| theorem $lawId:ident $bs* : $stmt := by $proof
          termination_by sizeOf $x:ident
          decreasing_by all_goals first | (simp_all only [$[$specs:ident],*]; omega) | decreasing_tactic))
    | none =>
      defs := defs.push (← `(command| def $w:ident $bs* : Bool := $disj))
      laws := laws.push (← `(command| theorem $lawId:ident $bs* : $stmt := by $proof))
    let ibs := m.binders
    if m.enum then
      if let [(o, ty)] := m.outputs then
        insts := insts.push (← `(command| instance $ibs:bracketedBinder* :
            Specimen.EnumAny $ty (fun $(mkIdent o):ident => @$rel $args*) :=
          ⟨fun $kont => $w $ins* $kont, fun $kont => $lawId $ins* $kont⟩))
    else
      insts := insts.push (← `(command| instance $ibs:bracketedBinder* : Decidable (@$rel $args*) :=
        decidable_of_iff _ ($lawId $ins*)))
  let block (cs : Array (TSyntax `command)) : TermElabM (Array (TSyntax `command)) := do
    if cs.size > 1 then return #[← `(command| mutual $cs* end)] else return cs
  return (← block defs) ++ (← block laws) ++ insts

partial def namedTelescope {α} (ty : Expr) (names : List Name) (k : Array Expr → TermElabM α)
    (acc : Array Expr := #[]) : TermElabM α := do
  match ← whnf ty with
  | .forallE _ d b bi =>
    let n := names.getD acc.size (Name.mkSimple s!"arg_{acc.size}")
    withLocalDecl n bi d fun x => namedTelescope (b.instantiate1 x) names k (acc.push x)
  | _ => k acc

/-- A mode's arguments, inputs, outputs with their types, and the inputs' binders; or why it has none
    (a universe-polymorphic relation, a proposition or type output). -/
def modeBinders (key : SpecKey) (argNames : List Name) :
    TermElabM (Except String (List Name × List Name × List (Name × Term) ×
      Array (TSyntax ``Lean.Parser.Term.bracketedBinder) × List Bool × List Name)) := do
  let indInfo ← getConstInfoInduct key.inductiveName
  namedTelescope indInfo.type argNames fun xs => do
    let mut binders := #[]
    let mut args := []
    let mut inputs := []
    let mut outputs := []
    let mut recs := []
    let mut types := []
    for h : i in [:xs.size] do
      let x := xs[i]
      let ty ← inferType x
      let n ← x.fvarId!.getUserName
      args := args ++ [n]
      if ty.hasLevelParam then return .error "is universe polymorphic"
      if key.outputIndices.contains i then
        if ty.isSort then return .error "produces a type"
        outputs := outputs ++ [(n, ← PrettyPrinter.delab ty)]
        continue
      inputs := inputs ++ [n]
      let isRec ← match (← whnf ty).getAppFn with
        | .const c _ => do
          match (← getEnv).find? c with
          | some (.inductInfo i) => pure (i.isRec || i.isNested)
          | _ => pure false
        | _ => pure false
      recs := recs ++ [isRec]
      if ty.isSort then
        -- a type parameter, with the equality the checks on its values need
        if ty.isProp then return .error "has a proposition parameter"
        types := types ++ [n]
        binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent n) : $(← PrettyPrinter.delab ty))))
        binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| [DecidableEq $(mkIdent n)]))
      else
        binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent n) : $(← PrettyPrinter.delab ty))))
    return .ok (args, inputs, outputs, binders, recs, types)

/-- Derive the total workers of a component's checkers and enumerators that can have them
    (`specimen.emitTotal`). `comp` is the component, each key with its worker's name and schedule;
    `siblings` its call rewriting, as the fuelled workers' code uses it. -/
def deriveTotals (comp : Array (SpecKey × Name × InductiveSchedule))
    (siblings : List (Name × List Nat × Name × DeriveSort)) : CommandElabM Unit := do
  let report := Lean.Option.get (← getOptions) specimen.reportTotal
  let env ← getEnv
  let say (msg : MessageData) : CommandElabM Unit := do if report then logInfo msg
  let mut ms : Array Member := #[]
  for (key, w, indSched) in comp do
    let enum := key.deriveSort == .Enumerator
    if !(enum || key.deriveSort == .Checker) || indSched.alreadyExists then continue
    let what := if enum then "enumerator" else "checker"
    let indInfo ← getConstInfoInduct key.inductiveName
    let rewrite (steps : List ScheduleStep) := (rewriteMutualCalls steps siblings).map fun
      | .Check (.Rec _ args) pol => .Check (.Rec w args) pol
      | .SuchThat vs (.Rec _ args) ps => .SuchThat vs (.Rec w args) ps
      | other => other
    let byCtor := (indSched.baseSchedules ++ indSched.recSchedules).map fun (c, (st, sort)) =>
      let outs := match sort with | .ProducerSchedule _ conc => conc | _ => []
      ({ ctor := c, steps := rewrite st, outs } : Rule)
    let some rules := indInfo.ctors.mapM (fun c => (byCtor.find? (·.ctor == c)))
      | say m!"{key.inductiveName}{key.outputIndices}: no total {what} (a constructor has no schedule)"; continue
    match ← liftTermElabM (modeBinders key indSched.argNames) with
    | .error why => say m!"{key.inductiveName}{key.outputIndices}: no total {what} ({why})"
    | .ok (args, inputs, outputs, binders, recInputs, types) =>
      ms := ms.push { key, worker := w, enum, args, inputs, outputs, binders, recInputs, types, rules }
  -- drop those with an unsupported step, and those that call them, to a fixpoint
  let mut changed := true
  while changed do
    changed := false
    let block := ms.toList.map fun m => (m.worker, m.enum)
    for m in ms do
      let why := m.rules.findSome? fun r => r.steps.findSome? (unsupported block)
      if let some why := why then
        say m!"{m.key.inductiveName}{m.key.outputIndices}: no total {if m.enum then "enumerator" else "checker"} ({why})"
        ms := ms.filter (·.worker != m.worker)
        changed := true
        break
  if ms.isEmpty then return
  let names := ms.toList.map fun m => m!"{m.key.inductiveName}{m.key.outputIndices}"
  let certs := structuralCerts env ms
  -- each certificate as a structural recursion, then each as a well-founded one on `sizeOf`
  let candidates : List (Option (Array Nat) × Bool) := match certs with
    | none => [(none, false)]
    | some cs =>
      -- structural only on inputs of recursive types (the others have no `brecOn`)
      let structural := cs.filter fun c => (List.range ms.size).all fun f => ms[f]!.recInputs.getD c[f]! false
      structural.map (some ·, false) ++ cs.map (some ·, true)
  if candidates.isEmpty then
    say m!"{names}: no total workers (no input decreases on every call)"
    return
  let saved ← get
  let errors (s : Command.State) := (s.messages.toList.filter (·.severity == .error)).length
  let mut why : Array String := #[]
  for (cert, wf) in candidates do
    let cmds ← liftTermElabM (blockCmds env ms cert wf)
    withScope (fun sc => { sc with opts := sc.opts.setBool `Elab.async false }) do
      for c in cmds do
        try elabCommand c catch e => logError e.toMessageData
    let env' ← getEnv
    let ns ← getCurrNamespace
    let ok := errors (← get) == errors saved && ms.all fun m =>
      env'.contains (ns ++ lawName m.worker m.enum) || env'.contains (lawName m.worker m.enum)
    if ok then
      let how := match cert with
        | some c => m!"{if wf then "well-founded, sizeOf" else "structural"} on {(List.range ms.size).map fun f => ms[f]!.inputs[c[f]!]!}"
        | none => m!"not recursive"
      say m!"{names}: total ({how})"
      return
    if (← IO.getEnv "SPECIMEN_TOTAL_DUMP").isSome then
      for c in cmds do
        let pp ← liftCoreM <| PrettyPrinter.ppCommand c
        IO.eprintln pp.pretty
    let errs := ((← get).messages.toList.filter (·.severity == .error)).drop (errors saved)
    if (← IO.getEnv "SPECIMEN_TOTAL_DUMP").isSome then
      for e in errs do IO.eprintln s!"ERROR {e.pos}: {← e.data.toString}"
    why := why ++ (← (errs.take 3).mapM (·.data.toString)).toArray
    set saved
  say m!"{names}: no total workers (Lean rejected every candidate: {("; ".intercalate why.toList).take 600})"

end Specimen.DeriveTotal
