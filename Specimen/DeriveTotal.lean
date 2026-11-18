import Specimen.MExp
import Specimen.Schedules
import Specimen.Debug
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

/-- The total worker of the fuelled worker `w`, and its law. -/
def totalName (w : Name) : Name := w ++ `dec
def lawName (w : Name) : Name := w ++ `dec_iff

/-- A checker of a block, as the total worker reads it. -/
structure Member where
  key : SpecKey
  /-- The fuelled worker's name; its calls name the block's other workers this way. -/
  worker : Name
  /-- The schedule's names for the inputs (every argument, for a checker). -/
  inputs : List Name
  binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  /-- Each constructor's schedule, in the relation's constructor order, its calls named by worker. -/
  rules : List (Name × List ScheduleStep)
  deriving Inhabited

/-- Why `step` keeps its checker fuelled, if it does. `block` is the workers that may get total ones. -/
def unsupported (block : List Name) : ScheduleStep → Option String
  | .Match .. | .Check (.NonRec _) _ => none
  | .Check (.Rec f _) true | .Check (.MutRec f _) true =>
    if block.contains f then none else some s!"calls {f}, which has no total worker"
  | .Check _ false => some "a negated recursive check"
  | .Unconstrained v .. => some s!"chooses {v}"
  | .SuchThat vs .. => some s!"chooses {vs.map (·.1)}"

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
partial def argOrigin (orig : Std.HashMap Name (Nat × Nat)) : ConstructorExpr → Option (Nat × Int)
  | .Unknown v => orig[v]?.map fun (i, d) => (i, (d : Int))
  | .Ctor _ args =>
    let os := (args.filter fun a => !(varsInConstructorExpr a).isEmpty).map (argOrigin orig)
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
def ruleCalls (env : Environment) (inputs : List Name) (steps : List ScheduleStep) :
    List (Name × List (Option (Nat × Int))) := Id.run do
  let mut orig : Std.HashMap Name (Nat × Nat) := {}
  for (x, i) in inputs.zipIdx do orig := orig.insert x (i, 0)
  let mut calls := []
  for step in steps do
    match step with
    | .Match _ s p =>
      if let some (i, d) := orig[s]? then
        for (v, k) in patDepths env p 0 do orig := orig.insert v (i, d + k)
    | .Check (.Rec f args) _ | .Check (.MutRec f args) _ =>
      calls := calls ++ [(f, args.map (argOrigin orig))]
    | _ => pure ()
  return calls

/-- Structural certificates for a block, at most `limit`: a decreasing input for each member such that
    every call passes, at the callee's, a strict subterm of the caller's. `none` for a block without
    calls, which needs none. -/
def structuralCerts (env : Environment) (ms : Array Member) (limit : Nat := 16) :
    Option (List (Array Nat)) := Id.run do
  let calls := ms.map fun m => m.rules.flatMap fun (_, st) => ruleCalls env m.inputs st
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

/-- A constructor's disjunct. -/
def ruleBody (env : Environment) (steps : List ScheduleStep) : TermElabM Term := do
  let mut body ← `(true)
  for step in steps.reverse do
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
        `($(mkIdent (totalName f)) $as* && $body)
      | _ => throwError "DeriveTotal: unsupported step"
  return body

/-- (→) for one disjunct, `h` its hypothesis: split it, then apply the constructor. -/
def fwdScript (rel ctor : Name) (steps : List ScheduleStep) : TermElabM (TSyntax `tactic) := do
  let mut ts : Array (TSyntax `tactic) := #[]
  for step in steps do
    match step with
    | .Match .. | .Check (.NonRec _) _ =>
      ts := ts.push (← `(tactic| (try split at h) <;> try contradiction))
    | .Check (.Rec f _) _ | .Check (.MutRec f _) _ =>
      ts := ts.push (← `(tactic| obtain ⟨hr, h⟩ := (Bool.and_eq_true _ _).mp h))
      ts := ts.push (← `(tactic| rw [$(mkIdent (lawName f)):ident] at hr))
    | _ => throwError "DeriveTotal: unsupported step"
  let _ := rel
  ts := ts.push (← `(tactic| subst_vars))
  ts := ts.push (← `(tactic| apply $(mkIdent ctor) <;> first | assumption | rfl))
  let gs ← ts.mapM fun t => `(tactic| all_goals $t:tactic)
  `(tactic| ($[$gs]*))

/-- (←) for one constructor, its disjunct chosen: discharge its steps by the constructor's premises. -/
def bwdScript (steps : List ScheduleStep) : TermElabM (TSyntax `tactic) := do
  let mut ts : Array (TSyntax `tactic) := #[]
  for step in steps do
    ts := ts.push (← `(tactic| try dsimp only))
    match step with
    | .Match .. => pure ()
    | .Check (.NonRec _) _ =>
      ts := ts.push (← `(tactic| split <;> try contradiction))
    | .Check (.Rec f _) _ | .Check (.MutRec f _) _ =>
      ts := ts.push (← `(tactic|
        refine (Bool.and_eq_true _ _).mpr ⟨by rw [$(mkIdent (lawName f)):ident]; assumption, ?_⟩))
    | _ => throwError "DeriveTotal: unsupported step"
  ts := ts.push (← `(tactic| try dsimp only))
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

/-- The block's definitions, laws and instances, with the structural certificate `cert`. -/
def blockCmds (env : Environment) (ms : Array Member) (cert : Option (Array Nat)) (wf : Bool := false) :
    TermElabM (Array (TSyntax `command)) := do
  let mut defs : Array (TSyntax `command) := #[]
  let mut laws : Array (TSyntax `command) := #[]
  let mut insts : Array (TSyntax `command) := #[]
  -- the constructors' `sizeOf` equations, for the laws' termination proofs
  let mut specs : Array Ident := #[]
  for m in ms do
    for (_, steps) in m.rules do
      for step in steps do
        let cs := match step with
          | .Match _ _ p => patCtors p
          | .Check (.Rec _ args) _ | .Check (.MutRec _ args) _ => args.flatMap exprCtors
          | _ => []
        for c in cs do
          let n := c ++ `sizeOf_spec
          if env.contains n && !specs.any (·.getId == n) then specs := specs.push (mkIdent n)
  for h : f in [:ms.size] do
    let m := ms[f]
    let bs := m.binders
    let w := mkIdent (totalName m.worker)
    let ins : Array Term := m.inputs.toArray.map fun n => mkIdent n
    let n := m.rules.length
    let mut disj : Term ← `(false)
    for h : i in [:n] do
      let d ← ruleBody env m.rules[i].2
      disj ← if i == 0 then `(($d)) else `($disj || ($d))
    let rel := mkIdent m.key.inductiveName
    let eqDef := mkIdent (totalName m.worker ++ `eq_def)
    -- (→): split the disjunction, then each disjunct
    let mut fwd : TSyntax `tactic ← fwdScript m.key.inductiveName m.rules[0]!.1 m.rules[0]!.2
    for h : i in [1:n] do
      let t ← fwdScript m.key.inductiveName m.rules[i]!.1 m.rules[i]!.2
      fwd ← `(tactic| exact Or.elim h (fun h => by $fwd:tactic) (fun h => by $t:tactic))
    -- (←): each constructor, its disjunct
    let mut bwds : Array (TSyntax `tactic) := #[]
    for h : i in [:n] do
      let path ← disjPath i n
      let t ← bwdScript m.rules[i].2
      bwds := bwds.push (← `(tactic| (refine $path; $t:tactic)))
    let lawId := mkIdent (lawName m.worker)
    let stmt ← `($w $ins* = true ↔ @$rel $ins*)
    let nexts ← bwds.mapM fun t => `(tactic| next => $t:tactic)
    let bwd ← `(tactic| (cases h; $[$nexts]*))
    let proof ← `(tacticSeq|
      rw [$eqDef:ident]
      try simp only [Bool.or_eq_true]
      refine ⟨fun h => ?_, fun h => ?_⟩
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
    insts := insts.push (← `(command| instance $bs:bracketedBinder* : Decidable (@$rel $ins*) :=
      decidable_of_iff _ ($lawId $ins*)))
  let block (cs : Array (TSyntax `command)) : TermElabM (Array (TSyntax `command)) := do
    if cs.size > 1 then return #[← `(command| mutual $cs* end)] else return cs
  return (← block defs) ++ (← block laws) ++ insts

/-- The binders of a checker's inputs, or why it has none (a type parameter, a dependent type). -/
partial def namedTelescope {α} (ty : Expr) (names : List Name) (k : Array Expr → TermElabM α)
    (acc : Array Expr := #[]) : TermElabM α := do
  match ← whnf ty with
  | .forallE _ d b bi =>
    let n := names.getD acc.size (Name.mkSimple s!"arg_{acc.size}")
    withLocalDecl n bi d fun x => namedTelescope (b.instantiate1 x) names k (acc.push x)
  | _ => k acc

def inputBinders (key : SpecKey) (argNames : List Name) :
    TermElabM (Except String (List Name × Array (TSyntax ``Lean.Parser.Term.bracketedBinder))) := do
  let indInfo ← getConstInfoInduct key.inductiveName
  namedTelescope indInfo.type argNames fun xs => do
    let mut binders := #[]
    let mut names := []
    for x in xs do
      let ty ← inferType x
      let n ← x.fvarId!.getUserName
      names := names ++ [n]
      if ty.hasLevelParam then return .error "is universe polymorphic"
      if ty.isSort then
        -- a type parameter, with the equality the checks on its values need
        if ty.isProp then return .error "has a proposition parameter"
        binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent n) : $(← PrettyPrinter.delab ty))))
        binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| [DecidableEq $(mkIdent n)]))
      else
        binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent n) : $(← PrettyPrinter.delab ty))))
    return .ok (names, binders)

/-- Derive the total workers of a component's checkers that can have them (`specimen.emitTotal`).
    `comp` is the component, each key with its worker's name and schedule; `siblings` its call
    rewriting, as the fuelled workers' code uses it. -/
def deriveTotals (comp : Array (SpecKey × Name × InductiveSchedule))
    (siblings : List (Name × List Nat × Name × DeriveSort)) : CommandElabM Unit := do
  let report := Lean.Option.get (← getOptions) specimen.reportTotal
  let env ← getEnv
  let say (msg : MessageData) : CommandElabM Unit := do if report then logInfo msg
  -- the checkers, their calls named by worker as in the fuelled code
  let mut ms : Array Member := #[]
  for (key, w, indSched) in comp do
    if key.deriveSort != .Checker || indSched.alreadyExists then continue
    let indInfo ← getConstInfoInduct key.inductiveName
    let rewrite (steps : List ScheduleStep) := (rewriteMutualCalls steps siblings).map fun
      | .Check (.Rec _ args) pol => .Check (.Rec w args) pol
      | other => other
    let byCtor := (indSched.baseSchedules ++ indSched.recSchedules).map fun (c, (st, _)) => (c, rewrite st)
    let some rules := indInfo.ctors.mapM (fun c => (byCtor.find? (·.1 == c)))
      | say m!"{key.inductiveName}: no total checker (a constructor has no schedule)"; continue
    match ← liftTermElabM (inputBinders key indSched.argNames) with
    | .error why => say m!"{key.inductiveName}: no total checker ({why})"
    | .ok (inputs, binders) => ms := ms.push { key, worker := w, inputs, binders, rules }
  -- drop those with an unsupported step, and those that call them, to a fixpoint
  let mut changed := true
  while changed do
    changed := false
    let block := ms.toList.map (·.worker)
    for m in ms do
      let why := m.rules.findSome? fun (_, st) => st.findSome? (unsupported block)
      if let some why := why then
        say m!"{m.key.inductiveName}: no total checker ({why})"
        ms := ms.filter (·.worker != m.worker)
        changed := true
        break
  if ms.isEmpty then return
  let names := ms.toList.map (·.key.inductiveName)
  let certs := structuralCerts env ms
  -- each certificate as a structural recursion, then each as a well-founded one on `sizeOf`
  let candidates : List (Option (Array Nat) × Bool) := match certs with
    | none => [(none, false)]
    | some cs => cs.map (some ·, false) ++ cs.map (some ·, true)
  if candidates.isEmpty then
    say m!"{names}: no total checker (no input decreases on every call)"
    return
  let saved ← get
  let mut why : Array String := #[]
  for (cert, wf) in candidates do
    let cmds ← liftTermElabM (blockCmds env ms cert wf)
    withScope (fun sc => { sc with opts := sc.opts.setBool `Elab.async false }) do
      for c in cmds do
        try elabCommand c catch e => logError e.toMessageData
    let env' ← getEnv
    let ns ← getCurrNamespace
    let ok := !(← get).messages.hasErrors && ms.all fun m =>
      env'.contains (ns ++ lawName m.worker) || env'.contains (lawName m.worker)
    if ok then
      let how := match cert with
        | some c => m!"{if wf then "well-founded, sizeOf" else "structural"} on {(List.range ms.size).map fun f => ms[f]!.inputs[c[f]!]!}"
        | none => m!"not recursive"
      say m!"{names}: total checkers ({how})"
      return
    if (← IO.getEnv "SPECIMEN_TOTAL_DUMP").isSome then
      for c in cmds do
        let pp ← liftCoreM <| PrettyPrinter.ppCommand c
        IO.eprintln pp.pretty
    let errs := (← get).messages.toList.filter (·.severity == .error)
    why := why ++ (← (errs.take 3).mapM (·.data.toString)).toArray
    set saved
  say m!"{names}: no total checker (Lean rejected every candidate: {("; ".intercalate why.toList).take 600})"

end Specimen.DeriveTotal
