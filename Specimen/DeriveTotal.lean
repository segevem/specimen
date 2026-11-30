import Specimen.MExp
import Specimen.Schedules
import Specimen.Debug
import Specimen.TotalFor
import Specimen.SizeChange
import Specimen.ModeProperty
import Specimen.TotalTactic
import Specimen.Scoring
import Lean.Elab.Command
import Specimen.WorkerRegistry

/-!
# Total checkers and enumerators

Under `specimen.emitTotal`, a derived checker or enumerator `W` whose schedules only match on what is
bound, check decidable premises, search total producers, and call workers of its own block on
smaller inputs, also gets a **total** worker, with no fuel and no size, whose termination Lean
checks. Every other one keeps only its fuelled worker.

* A checker's is `W.dec : inputs → Bool`, with its law `W.dec_iff : W.dec ins = true ↔ R ins` and a
  `Decidable` instance.
* An enumerator's is a program at any monad, `W.run : inputs → G out` (`Specimen.TotalFor`), with its
  law `W.run_holds : Holds (W.run ins) Q ↔ ∃ o, R ins o ∧ Q o` and a `TotalFor` instance. Its readings
  are the law's at their monads: `TotalFor.any`, a search (what a checker searches with, as
  `W.run (Gₘ := AnyM)`); `TotalFor.all`, its values; a generator's.

Both are one decision tree over the relation's constructors (`build`): the input matches joined, each
leaf a rule, each node's rules a balanced `||` (`Total.orElse`). A rule is its schedule: a match,
`match … | _ => false` (`Fail.fail`); a check, `if _ : P then … else false`; a call,
`V.dec args && …` (`Total.guard`); a search, `V.run args (fun o => …)` (`>>=`); its conclusion,
`true` (`pure outs`). Its termination argument is found beforehand (`SizeChange`), and Lean only
checks it, so the cost is predictable.

The laws are proved by recursive theorems rather than by the workers' functional induction: Lean's
`mutual_induct` for a structural block whose calls sit under a `match` in a non-tail position had
free variables (lean4#16567). Each direction is a fixed script read off the tree, the same for both
sorts but for the rule of each operation (`Bool.or_eq_true_iff`, `Total.holds_orElseW`, …): (→) splits
the disjunct's matches and checks, the impossible branches by `specimen_absurd`, and applies the
constructor; (←) takes the constructor's disjunct and discharges its steps by its premises.

The definitions, laws and instances of a block are elaborated as one transaction: if any part fails
the environment and messages are restored, and the block keeps only its fuelled workers.
-/

open Lean Meta Elab Term Command

namespace Specimen.DeriveTotal

open Schedules MExp SizeChange

/-- The total worker of the fuelled worker `w`, and its law: `w.dec` for a checker, `w.run` (a
    `TotalFor` program, at any monad) for an enumerator. -/
def totalName (w : Name) (enum : Bool) : Name := if enum then w ++ `run else w ++ `dec
def lawName (w : Name) (enum : Bool) : Name := if enum then w ++ `run_holds else w ++ `dec_iff
/-- The law's two directions: `mp` by recursion on the inputs, `mpr` on the derivation. -/
def mpName (w : Name) (enum : Bool) : Name := if enum then w ++ `run_mp else w ++ `dec_mp
def mprName (w : Name) (enum : Bool) : Name := if enum then w ++ `run_mpr else w ++ `dec_mpr

/-- An enumerator's monad, its binder's name. -/
def monadId : Ident := mkIdent `Gₘ

/-- The binders of an enumerator's monad, on its outputs' universe `l`:
    `{Gₘ : Type l → Type l} [Monad Gₘ] [Fail Gₘ] [Backtrack Gₘ]`, and (its laws) `[LawfulHolds Gₘ]`. -/
def monadBinders (lawful : Bool) (l : Level) : TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  let g := monadId
  let l : TSyntax `level := l.quote 0 true (fun _ => none)
  let bs := #[← `(Lean.Parser.Term.bracketedBinderF| {$g : Type $l → Type $l}),
    ← `(Lean.Parser.Term.bracketedBinderF| [Monad $g]),
    ← `(Lean.Parser.Term.bracketedBinderF| [Specimen.Fail $g]),
    ← `(Lean.Parser.Term.bracketedBinderF| [Specimen.Backtrack $g])]
  if lawful then return bs.push (← `(Lean.Parser.Term.bracketedBinderF| [Specimen.LawfulHolds $g]))
  return bs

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
  /-- An enumerator's outputs' universe (`Type l`), its program's monad's. -/
  outLevel : Level := levelZero
  /-- Each rule's weight in an enumerator's program (`ruleWeights`), in `rules`' order. -/
  weights : Array Nat := #[]
  deriving Inhabited

/-- Why `step` keeps its worker fuelled, if it does. `block` is the workers that may get total ones,
    each with whether it is an enumerator. -/
def unsupported (block : List (Name × Bool)) (finite : List Name := []) : ScheduleStep → Option String
  | .Match .. | .Check (.NonRec _) _ => none
  | .Check (.Rec f _) true | .Check (.MutRec f _) true =>
    if block.contains (f, false) then none else some s!"calls {f}, which has no total worker"
  | .Check _ false => some "a negated recursive check"
  | .SuchThat _ (.Rec f _) _ | .SuchThat _ (.MutRec f _) _ =>
    if block.contains (f, true) then none else some s!"searches with {f}, which has no total worker"
  | .SuchThat vs (.NonRec (_, args)) _ =>
    if vs.all fun (v, _) => args.any fun | .Unknown u => u == v | _ => false then none
    else some s!"chooses {vs.map (·.1)} inside an argument"
  | .Unconstrained v (.NonRec (n, [])) _ =>
    if finite.contains n then none else some s!"chooses {v}"
  | .Unconstrained v .. => some s!"chooses {v}"

open SizeChange in
/-- The block's calls as call matrices (`SizeChange`): entry `(i, j)` from the caller's input `i` to
    the callee's argument `j`, by `argOrigin`. -/
def blockCalls (env : Environment) (ms : Array Member) (depth : Nat)
    (sums : Name → List SizeSummary.Fact := fun _ => []) : List Call := Id.run do
  let idx (w : Name) : Option Nat := ms.findIdx? (·.worker == w)
  let mut out : List Call := []
  for h : f in [:ms.size] do
    let m := ms[f]
    for r in m.rules do
      for (g, args) in ruleCalls env m.inputs m.types r.steps sums do
        let some gi := idx g | continue
        let cols := ms[gi]!.inputs.length
        let mut mat : Array (Array (Option Entry)) :=
          Array.replicate m.inputs.length (Array.replicate cols none)
        for (os, j) in args.zipIdx do
          for (i, d, ident) in os do
            if i < m.inputs.length && j < cols then
              let e : Entry := { weight := cap depth d, ident }
              mat := mat.set! i (mat[i]!.set! j (some (match mat[i]![j]! with
                | some e' => e'.best e
                | none => e)))
        out := { caller := f, callee := gi, m := mat } :: out
  return out.reverse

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

/-! ### Renaming, for joining the rules' matches -/

partial def renCE (σ : Name → Name) : ConstructorExpr → ConstructorExpr
  | .Unknown u => .Unknown (σ u)
  | .Ctor c args => .Ctor c (args.map (renCE σ))
  | .TyCtor c args => .TyCtor c (args.map (renCE σ))
  | .FuncApp f args => .FuncApp f (args.map (renCE σ))
  | e => e

partial def renPat (σ : Name → Name) : Pattern → Pattern
  | .UnknownPattern u => .UnknownPattern (σ u)
  | .CtorPattern c args => .CtorPattern c (args.map (renPat σ))
  | p => p

def renSrc (σ : Name → Name) : Source → Source
  | .NonRec (n, args) => .NonRec (n, args.map (renCE σ))
  | .Rec f args => .Rec f (args.map (renCE σ))
  | .MutRec f args => .MutRec f (args.map (renCE σ))

def renStep (σ : Name → Name) : ScheduleStep → ScheduleStep
  | .Match e s p => .Match e (σ s) (renPat σ p)
  | .Check src pol => .Check (renSrc σ src) pol
  | .SuchThat vs src ps => .SuchThat (vs.map fun (v, t) => (σ v, t.map (renCE σ))) (renSrc σ src) ps
  | .Unconstrained v src ps => .Unconstrained (σ v) (renSrc σ src) ps

/-- The variables a rule's steps bind. -/
def boundVars (env : Environment) (steps : List ScheduleStep) : List Name :=
  steps.flatMap fun
    | .Match _ _ p => (patDepths env p 0).map (·.1)
    | .SuchThat vs _ _ => vs.map (·.1)
    | .Unconstrained v _ _ => [v]
    | _ => []

/-- The rule `i` with the variables it binds renamed apart from every other rule's. -/
def freshen (env : Environment) (i : Nat) (r : Rule) : Rule :=
  let bound := boundVars env r.steps
  let σ (n : Name) : Name := if bound.contains n then n.appendAfter s!"_r{i}" else n
  { r with steps := r.steps.map (renStep σ), outs := r.outs.map (renCE σ) }

/-- `q`'s variables as `p`'s, if the two patterns agree but for their variables' names. -/
partial def alpha (env : Environment) : Pattern → Pattern → Option (List (Name × Name))
  | .UnknownPattern a, .UnknownPattern b =>
    if env.isConstructor a || env.isConstructor b then (if a == b then some [] else none)
    else some [(b, a)]
  | .CtorPattern c as, .CtorPattern d bs =>
    if c == d && as.length == bs.length then
      (as.zip bs).foldlM (fun acc (x, y) => (acc ++ ·) <$> alpha env x y) []
    else none
  | .LitPattern l, .LitPattern m => if l == m then some [] else none
  | _, _ => none

/-- Whether no value matches both patterns. -/
partial def disjoint (env : Environment) : Pattern → Pattern → Bool
  | .CtorPattern c as, .CtorPattern d bs => c != d || (as.zip bs).any fun (x, y) => disjoint env x y
  | .LitPattern l, .LitPattern m => l != m
  | .UnknownPattern a, .UnknownPattern b => env.isConstructor a && env.isConstructor b && a != b
  | .UnknownPattern a, .CtorPattern d _ | .CtorPattern d _, .UnknownPattern a =>
    env.isConstructor a && a != d
  | _, _ => false

/-- A pattern's head: a constructor and its arguments, or none for a variable (literals are heads of
    an infinite type, never covered). -/
def patHead (env : Environment) : Pattern → Option (Name × List Pattern)
  | .CtorPattern c args => some (c, args)
  | .UnknownPattern u => if env.isConstructor u then some (u, []) else none
  | .LitPattern _ => some (`lit, [])

/-- Whether a value matching `q` (all variables, `n` of them) can escape every row of `rows`: whether
    a wildcard arm after them is reachable (Maranget's usefulness, for a vector of wildcards). -/
partial def useful (env : Environment) (rows : List (List Pattern)) (n : Nat) : Bool :=
  if n == 0 then rows.isEmpty else
  let heads := rows.filterMap fun r => r.head? >>= patHead env
  let sigma := heads.map (·.1) |>.eraseDups
  let complete := match sigma.head? with
    | some c => match env.find? c with
      | some (.ctorInfo ci) => match env.find? ci.induct with
        | some (.inductInfo ii) => ii.ctors.all sigma.contains
        | _ => false
      | _ => false
    | none => false
  if complete then
    sigma.any fun c =>
      let k := (heads.find? (·.1 == c)).map (·.2.length) |>.getD 0
      let spec := rows.filterMap fun r => match r with
        | p :: rest => match patHead env p with
          | some (c', args) => if c' == c then some (args ++ rest) else none
          | none => some ((List.replicate k (.UnknownPattern `_)) ++ rest)
        | [] => none
      useful env spec (k + n - 1)
  else
    let dflt := rows.filterMap fun r => match r with
      | p :: rest => if (patHead env p).isNone then some rest else none
      | [] => none
    useful env dflt (n - 1)

/-- Whether patterns cover their type (a wildcard after them is unreachable). -/
def exhaustive (env : Environment) (ps : List Pattern) : Bool :=
  !useful env (ps.map ([·])) 1

/-- A worker's body as a decision tree: a rule's remaining steps, or one match on an input that the
    rules it gathers all start with, its arms the rules with that pattern (up to renaming). -/
inductive Tree where
  | leaf (rule : Nat) (steps : List ScheduleStep) (outs : List ConstructorExpr)
  | node (explicit : Explicit) (s : Name) (arms : List (Pattern × List Tree)) (wildcard : Bool)
  deriving Inhabited

partial def Tree.rules : Tree → List Nat
  | .leaf i _ _ => [i]
  | .node _ _ arms _ => arms.flatMap fun (_, ts) => ts.flatMap Tree.rules

/-- Join the rules' leading matches: the rules that match one input first, with pairwise disjoint
    patterns (up to renaming), share one match on it. -/
partial def build (env : Environment) : List (Nat × List ScheduleStep × List ConstructorExpr) → List Tree
  | [] => []
  | items@((i, st, os) :: rest) =>
    match st with
    | .Match e s _ :: _ =>
      let (grp, others) := items.partition fun (_, st', _) => match st' with
        | .Match _ s' _ :: _ => s' == s
        | _ => false
      if grp.length < 2 then .leaf i st os :: build env rest else
      let classes := grp.foldl (init := ([] : List (Pattern × List (Nat × List ScheduleStep × List ConstructorExpr))))
        fun cls (j, st', os') => match st' with
          | .Match _ _ p' :: tl =>
            match cls.findIdx? (fun (q, _) => (alpha env q p').isSome) with
            | some k =>
              let (q, mems) := cls[k]!
              let σl := (alpha env q p').get!
              let σ (n : Name) : Name := (σl.lookup n).getD n
              cls.set k (q, mems ++ [(j, tl.map (renStep σ), os'.map (renCE σ))])
            | none => cls ++ [(p', [(j, tl, os')])]
          | _ => cls
      let pats := classes.map (·.1)
      let disj := pats.zipIdx.all fun (p, a) => pats.zipIdx.all fun (q, b) => a == b || disjoint env p q
      if !disj then .leaf i st os :: build env rest else
      let wildcard := !(pats.length == 1 && irrefutableErased env pats[0]!) && !exhaustive env pats
      .node e s (classes.map fun (q, mems) => (q, build env mems)) wildcard :: build env others
    | _ => .leaf i st os :: build env rest

/-- A search's variables in the order of the relation's arguments: the order of its mode's outputs,
    and of the tuple a `TotalFor` of several of them produces. -/
def searchOrder (vs : List (Name × Option ConstructorExpr)) (args : List ConstructorExpr) :
    List (Name × Option ConstructorExpr) :=
  let pos (v : Name) : Nat := (args.findIdx? fun | .Unknown u => u == v | _ => false).getD 0
  vs.mergeSort fun a b => pos a.1 ≤ pos b.1

/-- The `k`th of `n` components of the right-nested tuple `p`. -/
def projTerm (p : Term) (k n : Nat) : TermElabM Term := do
  let mut t := p
  for _ in [:k] do t ← `(Prod.snd $t)
  if n > 1 && k < n - 1 then t ← `(Prod.fst $t)
  return t

/-- The tuple `(t₁, …, tₙ)`. -/
def tupleTerm (ts : Array Term) : TermElabM Term := do
  let some last := ts.back? | `(())
  let mut t := last
  for x in ts.pop.reverse do t ← `(($x, $t))
  return t

/-- The type `T₁ × … × Tₙ`. -/
def tupleTy (ts : Array Term) : TermElabM Term := do
  let some last := ts.back? | `(Unit)
  let mut t := last
  for x in ts.pop.reverse do t ← `($x × $t)
  return t

partial def substCE (τ : Name → Option ConstructorExpr) : ConstructorExpr → ConstructorExpr
  | .Unknown u => (τ u).getD (.Unknown u)
  | .Ctor c args => .Ctor c (args.map (substCE τ))
  | .TyCtor c args => .TyCtor c (args.map (substCE τ))
  | .FuncApp f args => .FuncApp f (args.map (substCE τ))
  | e => e

/-- The `k`th of `n` components of the right-nested tuple variable `p`, as an expression. -/
def projCE (p : Name) (k n : Nat) : ConstructorExpr := Id.run do
  let mut e : ConstructorExpr := .Unknown p
  for _ in [:k] do e := .FuncApp ``Prod.snd [.Hole, .Hole, e]
  if n > 1 && k < n - 1 then e := .FuncApp ``Prod.fst [.Hole, .Hole, e]
  return e

/-- `fun p => hyp`, the search's variables (in order) its components. -/
def tupleProp (vs : List (Name × Option ConstructorExpr)) (hyp : HypothesisExpr) : TermElabM Term := do
  let n := vs.length
  let τ (u : Name) : Option ConstructorExpr := (vs.findIdx? (·.1 == u)).map fun k => projCE `p k n
  let h ← hypTerm (hyp.1, hyp.2.map (substCE τ))
  `(fun $(mkIdent `p):ident => $h)

/-- `fun p => match p with | (v₁, …, vₙ) => body` over the search's variables, in order. -/
def tupleLam (vs : List (Name × Option ConstructorExpr)) (body : Term) : TermElabM Term := do
  let pat ← tupleTerm (vs.toArray.map fun (v, _) => mkIdent v)
  `(fun $(mkIdent `p):ident => match $(mkIdent `p):ident with | $pat => $body)

/-- A rule's remaining steps as a term: a checker's `Bool`, or (`enum`) an enumerator's program. -/
def ruleBody (env : Environment) (enum : Bool) (dv : List Name) (steps : List ScheduleStep)
    (outs : List ConstructorExpr) : TermElabM Term := do
  let fail : Term ← if enum then `(Specimen.Fail.fail) else `(false)
  let mut body ← if enum then do
      let os ← outs.toArray.mapM fun e => do
        let (stx, _) ← (mexpToTSyntax (constructorExprToMExp .allowImplicit e) .Checker).run #[]
        pure stx
      `(pure $(← tupleTerm os))
    else `(true)
  -- a search's continuation: `fun v => k`, or over a tuple of several
  let kontOf (vs : List (Name × Option ConstructorExpr)) (body : Term) : TermElabM Term :=
    if vs.length ≥ 2 then tupleLam vs body else lams vs body
  -- a search of `P`'s `TotalFor` with continuation `k`: bound in a program, `any` in a checker
  let searchP (p k : Term) : TermElabM Term :=
    if enum then `(Specimen.TotalFor.run (P := $p) >>= $k) else `(Specimen.TotalFor.any (P := $p) $k)
  for step in steps.reverse do
    body ← match step with
      | .Match explicit s p => do
        let lhs ← compilePattern explicit p
        if irrefutableErased env p then `(match $(mkIdent s):ident with | $lhs => $body)
        else `(match $(mkIdent s):ident with | $lhs => $body | _ => $fail)
      | .Check (.NonRec hyp) pol => do
        let h ← hypTerm hyp
        if pol then `(if _ : $h then $body else $fail) else `(if _ : $h then $fail else $body)
      | .Check (.Rec f args) _ | .Check (.MutRec f args) _ => do
        let as ← args.toArray.mapM ctorTerm
        if enum then `(Specimen.Total.guard ($(mkIdent (totalName f false)) $as*) $body)
        else `($(mkIdent (totalName f false)) $as* && $body)
      | .SuchThat vs (.Rec f args) _ | .SuchThat vs (.MutRec f args) _ => do
        let as ← args.toArray.mapM ctorTerm
        let k ← kontOf vs body
        if enum then `($(mkIdent (totalName f true)) $as* >>= $k)
        else `($(mkIdent (totalName f true)) ($monadId:ident := Specimen.AnyM) $as* $k)
      | .Unconstrained v (.NonRec hyp) _ => do
        -- a value of a finite type: all of them searched (`AllValues`)
        let ty ← hypTerm hyp
        searchP (← `(fun (_ : $ty) => True)) (← `(fun ($(mkIdent v) : $ty) => $body))
      | .SuchThat [v] (.NonRec hyp) _ => do
        let p ← lams [v] (← hypTerm hyp)
        if dv.contains v.1 then
          -- told why the value satisfies the premise, for a recursive call on it (`anyD`)
          let k ← match v.2 with
            | some ty => do `(fun ($(mkIdent v.1) : $(← ctorTerm ty)) _ => $body)
            | none => `(fun $(mkIdent v.1):ident _ => $body)
          if enum then `(Specimen.TotalFor.runD (P := $p) $k) else `(Specimen.TotalFor.anyD (P := $p) $k)
        else searchP p (← lams [v] body)
      | .SuchThat vs (.NonRec hyp) _ => do
        let vs := searchOrder vs hyp.2
        searchP (← tupleProp vs hyp) (← tupleLam vs body)
      | _ => throwError "DeriveTotal: unsupported step"
  return body

/-- A tree's weight: its rules', summed (`Member.weights`). -/
partial def treeWeight (ws : Array Nat) : Tree → Nat
  | .leaf i _ _ => ws.getD i 1
  | .node _ _ arms _ => arms.foldl (fun acc (_, ts) => acc + ts.foldl (fun a t => a + treeWeight ws t) 0) 0

mutual
partial def treesBody (env : Environment) (enum : Bool) (dv : List Name) (ts : List Tree)
    (ws : Array Nat := #[]) : TermElabM Term := do
  -- (a balanced disjunction: a rule's disjunct is `log n` deep, for the laws' scripts; an
  -- enumerator's, `orElseW`, each side weighted by its rules': each rule picked in proportion to its
  -- weight)
  match ts with
  | [] => if enum then `(Specimen.Fail.fail) else `(false)
  | [t] => do `(($(← treeBody env enum dv ws t)))
  | _ =>
    let mid := ts.length / 2
    let l ← treesBody env enum dv (ts.take mid) ws
    let r ← treesBody env enum dv (ts.drop mid) ws
    if enum then
      let wl := Syntax.mkNumLit (toString ((ts.take mid).foldl (fun a t => a + treeWeight ws t) 0))
      let wr := Syntax.mkNumLit (toString ((ts.drop mid).foldl (fun a t => a + treeWeight ws t) 0))
      `(Specimen.Total.orElseW $wl $wr ($l) ($r))
    else `(($l) || ($r))

partial def treeBody (env : Environment) (enum : Bool) (dv : List Name) (ws : Array Nat := #[]) :
    Tree → TermElabM Term
  | .leaf _ st os => ruleBody env enum dv st os
  | .node e s arms wildcard => do
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for (p, ts) in arms do
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $(← compilePattern e p) => $(← treesBody env enum dv ts ws)))
    if wildcard then
      let fail : Term ← if enum then `(Specimen.Fail.fail) else `(false)
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => $fail))
    `(match $(mkIdent s):ident with $alts:matchAlt*)
end

/-- (→) by strong induction on the measure's value (`Nat.strongRecOn`), not as a recursive theorem:
    a recursive call's law is the induction hypothesis `ih` at the callee's measure, the callee's
    conjunct (`index` of `size`), its decrease proved by `dec`. -/
structure StrongMode where
  ih : Ident
  index : Name → Option Nat
  size : Nat
  dec : TSyntax `tactic

/-- The `k`th of `n` conjuncts of `e` (`(A ∧ (B ∧ C))`). -/
partial def andProj (e : Term) (k n : Nat) : TermElabM Term := do
  if n ≤ 1 then return e
  if k == 0 then `(($e).1) else andProj (← `(($e).2)) (k - 1) (n - 1)

/-- A call's (→), as a function of its hypothesis: a callee of the block's `mp`, a search's law. `enum`
    is the callee's sort, `caller` the caller's: a checker searches with an enumerator's program at
    `AnyM`, and an enumerator's search is a `bind`, taken apart first (by `fwdScript`). -/
def lawApp (arity : Name → Nat) (enum : Bool) (caller : Bool) (sm : Option StrongMode := none) :
    Source → TermElabM Term
  | .Rec f _ | .MutRec f _ => do
    let holes ← (List.range (arity f)).toArray.mapM fun _ => `(_)
    let mut law ← `(($(mkIdent (mpName f enum)) $holes*))
    if let some sm := sm then
      if let some k := sm.index f then
        let e ← `(($(sm.ih) _ (by $(sm.dec):tactic)))
        law ← `(($(← andProj e k sm.size) $holes* rfl))
    if enum && !caller then `(fun h => $law ((Specimen.anyM_iff _ _).mp h)) else pure law
  | .NonRec _ =>
    if caller then `((Specimen.TotalFor.run_holds _).mp) else `((Specimen.TotalFor.any_iff _).mp)

/-- (→) for a rule's remaining steps, `h` its hypothesis: split it, then apply the constructor (an
    enumerator's conclusion outputs read off `h`, the continuation's acceptance). -/
def fwdScript (arity : Name → Nat) (enum : Bool) (dv : List Name) (ctor : Name) (steps : List ScheduleStep)
    (outs : List ConstructorExpr) (ri : Nat := 0) (sm : Option StrongMode := none) :
    TermElabM (TSyntax `tactic) := do
  let mut ts : Array (TSyntax `tactic) := #[]
  for step in steps do
    match step with
    | .Match .. =>
      ts := ts.push (← `(tactic| (try split at h) <;> try specimen_absurd))
    | .Check (.NonRec _) _ =>
      -- (the check's `dite`, split on its condition: `split` would simplify all of `h`)
      ts := ts.push (← `(tactic| (first | specimen_dite at h | (try split at h)) <;> try specimen_absurd))
    | .Check src _ =>
      if enum then
        ts := ts.push (← `(tactic| obtain ⟨hr, h⟩ := Specimen.Total.holds_guard.mp h))
      else
        ts := ts.push (← `(tactic| obtain ⟨hr, h⟩ := (Bool.and_eq_true _ _).mp h))
      ts := ts.push (← `(tactic| replace hr := $(← lawApp arity false enum sm src) hr))
    | .SuchThat vs src@(.NonRec hyp) _ =>
      -- (an enumerator's search: its `bind`, then the searched program's law; `runD`'s at once)
      if enum && !vs.any (dv.contains ·.1) then
        ts := ts.push (← `(tactic| replace h := Specimen.LawfulHolds.holds_bind.mp h))
      if vs.length ≥ 2 then
        -- one tuple, taken apart
        let vs := (searchOrder vs hyp.2).map (·.1)
        ts := ts.push (← `(tactic| replace h := $(← lawApp arity true enum sm src) h))
        let ps ← vs.toArray.mapM fun v => `(Lean.Parser.Tactic.rcasesPatLo| $(mkIdent v):ident)
        ts := ts.push (← `(tactic| obtain ⟨p, hr, h⟩ := h))
        ts := ts.push (← `(tactic| obtain ⟨$[$ps],*⟩ := p))
        ts := ts.push (← `(tactic| ((try dsimp only at hr); try specimen_whnf at h)))
      else
        let law ← if vs.any (dv.contains ·.1) then
            (if enum then `(Specimen.TotalFor.holds_runD.mp) else `((Specimen.TotalFor.anyD_iff _).mp))
          else lawApp arity true enum sm src
        ts := ts.push (← `(tactic| replace h := $law h))
        for (v, _) in vs do
          ts := ts.push (← `(tactic| obtain ⟨$(mkIdent v):ident, h⟩ := h))
        ts := ts.push (← `(tactic| obtain ⟨hr, h⟩ := h))
        ts := ts.push (← `(tactic| try specimen_whnf at h))
    | .SuchThat vs src _ =>
      if enum then ts := ts.push (← `(tactic| replace h := Specimen.LawfulHolds.holds_bind.mp h))
      ts := ts.push (← `(tactic| replace h := $(← lawApp arity true enum sm src) h))
      for (v, _) in vs do
        ts := ts.push (← `(tactic| obtain ⟨$(mkIdent v):ident, h⟩ := h))
      ts := ts.push (← `(tactic| obtain ⟨hr, h⟩ := h))
      ts := ts.push (← `(tactic| try specimen_whnf at h))
    | .Unconstrained v _ _ =>
      if enum then
        ts := ts.push (← `(tactic| replace h := (Specimen.TotalFor.run_holds _).mp (Specimen.LawfulHolds.holds_bind.mp h)))
      else
        ts := ts.push (← `(tactic| replace h := (Specimen.TotalFor.any_iff _).mp h))
      ts := ts.push (← `(tactic| obtain ⟨$(mkIdent v):ident, -, h⟩ := h))
      ts := ts.push (← `(tactic| try specimen_whnf at h))
  ts := ts.push (← `(tactic| subst_vars))
  if enum then
    let holes ← outs.toArray.mapM fun _ => `(_)
    ts := ts.push (← `(tactic| refine ⟨$[$holes],*, ?_, Specimen.LawfulHolds.holds_pure.mp h⟩))
  -- (`assumption` may fill a premise with another of the same shape, choosing a value wrongly:
  -- then a search over which hypothesis fills which premise)
  -- (first with the values the rule searched for given by the constructor's binders' names, as the
  -- rule names them, `x_rN`, where the script's `obtain`s keep them accessible)
  let searched := steps.flatMap fun
    | .SuchThat vs _ _ => vs.map (·.1)
    | .Unconstrained v _ _ => [v]
    | _ => []
  let ci ← getConstInfoCtor ctor
  let named ← forallTelescopeReducing ci.type fun xs _ => xs.toList.filterMapM fun x => do
    let n ← x.fvarId!.getUserName
    let v := Name.mkSimple s!"{n}_r{ri}"
    if searched.contains v then
      return some (← `(Lean.Parser.Term.namedArgument| ($(mkIdent n) := $(mkIdent v))))
    return none
  let app : Term := Syntax.mkApp (mkIdent ctor) (named.toArray.map fun a => ⟨a.raw⟩)
  ts := ts.push (← `(tactic| first
    | (apply $app <;> first | assumption | rfl)
    | specimen_apply $(mkIdent ctor):ident
    | solve_by_elim only [$(mkIdent ctor):ident, rfl, *]
    -- (else the constructor applied, what is left an error that shows it)
    | (apply $(mkIdent ctor) <;> try first | assumption | rfl)))
  let gs ← ts.mapM fun t => `(tactic| all_goals $t:tactic)
  `(tactic| ($[$gs]*))

/-- (←) for a rule's remaining steps: discharge them by the constructor's premises (an enumerator's
    final step, the continuation, by `hk`). A check whose condition the simplifier has decided has no
    `if` left to split. -/
def bwdScript (arity : Name → Nat) (enum : Bool) (dv : List Name) (steps : List ScheduleStep)
    (bound : List Name := []) (ih : Bool := false) : TermElabM (TSyntax `tactic) := do
  let mut ts : Array (TSyntax `tactic) := #[]
  for step in steps do
    ts := ts.push (← `(tactic| try specimen_whnf))
    match step with
    | .Match .. => pure ()
    | .Check (.NonRec _) _ =>
      ts := ts.push (← `(tactic| first | specimen_dite | (try (split <;> try contradiction))))
    | .Check (.Rec f _) _ | .Check (.MutRec f _) _ =>
      -- the premise's derivation, a part of this one: the callee's `mpr`, by structural recursion
      let holes ← (List.range (arity f)).toArray.mapM fun _ => `(_)
      let pr ← if ih then `(by assumption)
        -- (the premise's induction hypothesis, by the recursor: a hypothesis)
        else `($(mkIdent (mprName f false)) $holes* (by assumption))
      if enum then ts := ts.push (← `(tactic| refine Specimen.Total.holds_guard.mpr ⟨$pr, ?_⟩))
      else ts := ts.push (← `(tactic| refine (Bool.and_eq_true _ _).mpr ⟨$pr, ?_⟩))
    | .SuchThat vs (.Rec f _) _ | .SuchThat vs (.MutRec f _) _ =>
      let ins ← (List.range (arity f)).toArray.mapM fun _ => `(_)
      let holes := ins ++ (← vs.toArray.mapM fun (v, _) => if bound.contains v then `($(mkIdent v):ident) else `(_))
      -- (an enumerator's search: its `bind`; a checker's: the program at `AnyM`)
      if enum then ts := ts.push (← `(tactic| apply Specimen.LawfulHolds.holds_bind.mpr))
      else ts := ts.push (← `(tactic| apply (Specimen.anyM_iff _ _).mpr))
      if ih then
        ts := ts.push (← `(tactic| apply_assumption))
      else
      ts := ts.push (← `(tactic| refine $(mkIdent (mprName f true)) $holes* (by assumption) ?_))
      ts := ts.push (← `(tactic| try specimen_whnf))
    | .SuchThat vs (.NonRec _) _ =>
      -- (the witnesses: the constructor's fields, named as the rule names them; `_` would leave
      -- `assumption` to choose, and a premise of the same shape for another value may come first)
      let holes ← vs.toArray.mapM fun (v, _) => if bound.contains v then `($(mkIdent v):ident) else `(_)
      -- (the law's arguments from the goal, before the premise is looked for)
      if vs.any (dv.contains ·.1) then
        if enum then ts := ts.push (← `(tactic| apply Specimen.TotalFor.holds_runD.mpr))
        else ts := ts.push (← `(tactic| apply (Specimen.TotalFor.anyD_iff _).mpr))
      else if enum then
        ts := ts.push (← `(tactic| apply Specimen.LawfulHolds.holds_bind.mpr))
        ts := ts.push (← `(tactic| apply (Specimen.TotalFor.run_holds _).mpr))
      else
        ts := ts.push (← `(tactic| apply (Specimen.TotalFor.any_iff _).mpr))
      -- (the premise a hypothesis, or an equation the constructor's conclusion makes true)
      if vs.length ≥ 2 then
        ts := ts.push (← `(tactic| refine ⟨$(← tupleTerm holes), by first | assumption | rfl, ?_⟩))
      else
        ts := ts.push (← `(tactic| refine ⟨$[$holes],*, by first | assumption | rfl, ?_⟩))
      ts := ts.push (← `(tactic| try specimen_whnf))
    | .Unconstrained v _ _ =>
      -- the witness: the constructor's field for it, named as the schedule names it
      if enum then
        ts := ts.push (← `(tactic| refine Specimen.LawfulHolds.holds_bind.mpr
          ((Specimen.TotalFor.run_holds _).mpr ⟨$(mkIdent v), trivial, ?_⟩)))
      else
        ts := ts.push (← `(tactic| refine Specimen.TotalFor.any_of $(mkIdent v) trivial ?_))
      ts := ts.push (← `(tactic| try specimen_whnf))
  ts := ts.push (← `(tactic| try specimen_whnf))
  if enum then
    ts := ts.push (← `(tactic| exact Specimen.LawfulHolds.holds_pure.mpr hk))
  else
    ts := ts.push (← `(tactic| rfl))
  -- (each step on the goals it applies to: an open witness of a drawn value is one it does not)
  let gs ← ts.mapM fun t => `(tactic| first | done | any_goals $t:tactic)
  `(tactic| ($[$gs]*))

/-- The `i`th of `n` left-nested disjuncts (`((d₀ ∨ d₁) ∨ d₂) …`), as a term with a hole. -/
partial def disjPath (enum : Bool) (i n : Nat) : TermElabM Term := do
  -- (the `i`th of `n` in `treesBody`'s balanced disjunction; by `Bool.or_eq_true_iff`, not `simp`;
  -- an enumerator's, by `holds_orElseW`)
  if n ≤ 1 then `(?_)
  else
    let mid := n / 2
    let or : Term ← if enum then `(Specimen.Total.holds_orElseW.mpr) else `(Bool.or_eq_true_iff.mpr)
    if i < mid then `($or (Or.inl $(← disjPath enum i mid)))
    else `($or (Or.inr $(← disjPath enum (i - mid) (n - mid))))

mutual
/-- (→) for `h : (t₁ || … || tₙ) = true`. -/
partial def fwdTrees (arity : Name → Nat) (enum : Bool) (dv : List Name) (ctors : Array Name) (ts : List Tree)
    (sm : Option StrongMode := none) :
    TermElabM (TSyntax `tactic) := do
  match ts with
  | [] => `(tactic| first | specimen_absurd | contradiction)
  | [t] => fwdTree arity enum dv ctors sm t
  | _ =>
    -- (`treesBody`'s balanced disjunction, halved)
    let mid := ts.length / 2
    let l ← fwdTrees arity enum dv ctors (ts.take mid) sm
    let r ← fwdTrees arity enum dv ctors (ts.drop mid) sm
    let or : Term ← if enum then `(Specimen.Total.holds_orElseW.mp) else `(Bool.or_eq_true_iff.mp)
    `(tactic| (replace h := $or h; rcases h with h | h
               next => $l:tactic
               next => $r:tactic))

partial def fwdTree (arity : Name → Nat) (enum : Bool) (dv : List Name) (ctors : Array Name)
    (sm : Option StrongMode := none) : Tree → TermElabM (TSyntax `tactic)
  | .leaf i st os => fwdScript arity enum dv ctors[i]! st os i sm
  | .node _ s [(p, ts)] false => do
    -- a structure's one constructor: Lean may have compiled the match away (to projections), so
    -- `split` would take the next `if` (another rule's check); take the variable apart instead
    if irrefutableErased (← getEnv) p then
      return ← `(tactic| (cases $(mkIdent s):ident; (try dsimp only at h); $(← fwdTrees arity enum dv ctors ts sm):tactic))
    `(tactic| (split at h; next => $(← fwdTrees arity enum dv ctors ts sm):tactic; all_goals first | specimen_absurd | contradiction))
  | .node _ _ arms _ => do
    let mut nexts : Array (TSyntax `tactic) := #[]
    for (_, ts) in arms do
      nexts := nexts.push (← `(tactic| next => $(← fwdTrees arity enum dv ctors ts sm):tactic))
    `(tactic| (split at h; $[$nexts]*; all_goals first | specimen_absurd | contradiction))
end

mutual
/-- (←) for rule `i`: in `(t₁ || … || tₙ) = true`, its tree's disjunct. -/
partial def bwdTrees (arity : Name → Nat) (enum : Bool) (dv : List Name) (ts : List Tree) (i : Nat)
    (bound : List Name := []) (ih : Bool := false) :
    TermElabM (TSyntax `tactic) := do
  let some j := ts.findIdx? (·.rules.contains i) | `(tactic| fail "DeriveTotal: rule not found")
  let t ← bwdTree arity enum dv ts[j]! i bound ih
  if ts.length == 1 then return t
  `(tactic| (refine $(← disjPath enum j ts.length); $t:tactic))

partial def bwdTree (arity : Name → Nat) (enum : Bool) (dv : List Name) (t : Tree) (i : Nat)
    (bound : List Name := []) (ih : Bool := false) : TermElabM (TSyntax `tactic) :=
  match t with
  | .leaf _ st _ => bwdScript arity enum dv st bound ih
  | .node _ _ arms _ => do
    let some (_, ts) := arms.find? (fun (_, ts) => ts.any (·.rules.contains i))
      | `(tactic| fail "DeriveTotal: rule not found")
    `(tactic| ((try specimen_whnf); $(← bwdTrees arity enum dv ts i bound ih):tactic))
end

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

/-- Decidable checks moved before the recursive checks and searches that precede them, where what
    they check is bound by then: a failing check then stops the rule before its recursion. Matches
    and checks keep their order. -/
def hoistChecks (env : Environment) (inputs : List Name) (steps : List ScheduleStep) : List ScheduleStep := Id.run do
  let mut out : Array ScheduleStep := #[]
  for step in steps do
    match step with
    | .Check (.NonRec (_, args)) _ =>
      let vs := args.flatMap varsInConstructorExpr
      let mut floor := 0
      for h : k in [:out.size] do
        match out[k] with
        | .Match .. | .Check (.NonRec _) _ => floor := k + 1
        | _ => pure ()
      let mut p := floor
      while p < out.size && !(vs.all fun v => inputs.contains v || (boundVars env (out.extract 0 p).toList).contains v) do
        p := p + 1
      out := ((out.extract 0 p).push step) ++ out.extract p out.size
    | _ => out := out.push step
  return out.toList

/-- The measure a certificate gives member `f`, if it is well-founded. -/
def certMeasure (ms : Array Member) (cert : SizeChange.Cert) (f : Nat) : TermElabM (Option Term) := do
  let sz (p : Nat) : TermElabM Term := `(sizeOf $(mkIdent ms[f]!.inputs[p]!))
  match cert with
  | .none => return none
  | .structural c | .single c => return some (← sz c[f]!)
  | .sum S =>
    let ts ← S[f]!.toArray.mapM sz
    let mut t := ts[0]!
    for x in ts.extract 1 ts.size do t ← `($t + $x)
    return some t
  | .scaled c r k =>
    `($(Syntax.mkNumLit (toString k)) * $(← sz c[f]!) + $(Syntax.mkNumLit (toString r[f]!)))
  | .lex L =>
    let ts ← L[f]!.toArray.mapM fun | some p => sz p | none => `((0 : Nat))
    if ts.size == 1 then return some ts[0]! else
    let mut t := ts.back!
    for x in ts.pop.reverse do t ← `(($x, $t))
    return some t

def certString (ms : Array Member) : SizeChange.Cert → String
  | .none => "not recursive"
  | .structural c => s!"structural on {(List.range ms.size).map fun f => ms[f]!.inputs[c[f]!]!}"
  | .single c => s!"well-founded, sizeOf {(List.range ms.size).map fun f => ms[f]!.inputs[c[f]!]!}"
  | .sum S => s!"well-founded, sum of sizeOf {(List.range ms.size).map fun f => S[f]!.map (ms[f]!.inputs[·]!)}"
  | .scaled c r k => s!"well-founded, {k} * sizeOf {(List.range ms.size).map fun f => ms[f]!.inputs[c[f]!]!} + {r.toList}"
  | .lex L => s!"well-founded, lexicographic {(List.range ms.size).map fun f => L[f]!.map fun | some p => toString ms[f]!.inputs[p]! | none => "0"}"

/-- The names a binder list binds, as `intro` patterns (an instance's: `_`), and those of its explicit
    binders, as arguments. -/
def binderNames (bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) : TermElabM (Array Term × Array Term) := do
  let mut pats : Array Term := #[]
  let mut args : Array Term := #[]
  for b in bs do
    let b := b.raw
    if b.getKind == ``Lean.Parser.Term.instBinder then pats := pats.push (← `(_))
    else
      for id in b[1].getArgs do
        pats := pats.push ⟨id⟩
        if b.getKind == ``Lean.Parser.Term.explicitBinder then args := args.push ⟨id⟩
  return (pats, args)

/-- A member's (←) for one constructor, through the relations' recursor: the constructor's fields
    named as its scripts name them (`none`: unnamed), and the script, with its premises' induction
    hypotheses for the recursive calls. -/
structure RecCase where
  names : List (Option Name)
  script : TSyntax `tactic
  deriving Inhabited

/-- A member's (←) by the recursor: what `mprByRec` needs of it. -/
structure RecMpr where
  rel : Name
  enum : Bool
  args : List Name
  inputs : List Name
  outputs : List Name
  /-- The total worker (`w.dec`, `w.any`) and the (←) theorem's name. -/
  total : Name
  mpr : Name
  kont : Ident
  hk : Ident
  cases : Array RecCase
  deriving Inhabited

/-- A block's commands: its definitions and (→) laws, its (←) laws by structural recursion, its
    `iff`s and instances; and what its (←) laws by the recursor need. -/
structure BlockCmds where
  pre : Array (TSyntax `command)
  mprs : Array (TSyntax `command)
  post : Array (TSyntax `command)
  recs : Array RecMpr

/-- The block's definitions, laws and instances, with the certificate `cert`. -/
def blockCmds (env : Environment) (ms : Array Member) (cert : SizeChange.Cert)
    (sums : Name → List (SizeSummary.Fact × Name) := fun _ => []) :
    TermElabM BlockCmds := do
  let mut recs : Array RecMpr := #[]
  let mut defs : Array (TSyntax `command) := #[]
  let mut laws : Array (TSyntax `command) := #[]
  let mut mprs : Array (TSyntax `command) := #[]
  let mut iffs : Array (TSyntax `command) := #[]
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
  -- (an argument a rule wrapped in `id`, `HasType (id x₂)`: its `sizeOf` the argument's)
  specs := specs.push (mkIdent ``id_eq)
  let arity (w : Name) : Nat := match ms.find? (·.worker == w) with
    | some m => m.inputs.length + (if m.enum then 1 else 0)
    | none => 0
  let kont := mkIdent `kont
  -- (→) by strong induction on a natural-number measure (`StrongMode`), when the certificate gives one
  let strong := specimen.totalMpStrong.get (← getOptions) &&
    (match cert with | .structural _ | .single _ | .sum _ | .scaled .. => true | _ => false)
  let ihId := mkIdent `ih
  let nId := mkIdent `μn
  let mut strongPs : Array Term := #[]
  let mut strongProofs : Array Term := #[]
  let mut strongProjs : Array (Ident × Array (TSyntax ``Lean.Parser.Term.bracketedBinder) × Term × Array Term) := #[]
  for h : f in [:ms.size] do
    let m := ms[f]
    let w := mkIdent (totalName m.worker m.enum)
    let ins : Array Term := m.inputs.toArray.map fun n => mkIdent n
    let args : Array Term := m.args.toArray.map fun n => mkIdent n
    let outs : Array Term := m.outputs.toArray.map fun (n, _) => mkIdent n
    -- an enumerator's outputs, one value (a tuple of several), and its law's predicate on them
    let outTy ← tupleTy (m.outputs.toArray.map (·.2))
    let outTup ← tupleTerm outs
    let kb ← `(Lean.Parser.Term.bracketedBinderF| ($kont : $outTy → Prop))
    -- the definition's binders, and the laws': an enumerator's monad, its `LawfulHolds` and predicate
    let mbs ← monadBinders false m.outLevel
    let mlbs ← monadBinders true m.outLevel
    let dbs := if m.enum then mbs ++ m.binders else m.binders
    let bs := if m.enum then (mlbs ++ m.binders).push kb else m.binders
    let resTy : Term ← if m.enum then `($monadId $outTy) else `(Bool)
    -- what the law is about: `Holds (w ins) kont`, `w ins = true`
    let call : Term ← if m.enum then `(Specimen.LawfulHolds.Holds ($w ($monadId:ident := $monadId) $ins*) $kont)
      else `($w $ins* = true)
    let ctors := m.rules.toArray.map (·.ctor)
    let items := m.rules.zipIdx.map fun (r, i) =>
      let r := freshen env i r
      (i, hoistChecks env m.inputs r.steps, r.outs)
    -- the searches whose value a later recursive call takes, bounded by a size summary: decided
    -- again, so the call's termination proof has the premise (`anyD`)
    let mut dv : List Name := []
    let mut sizeLemmas : List Name := []
    for (_, steps, _) in items do
      for (st, j) in steps.zipIdx do
        let .SuchThat [(v, _)] (.NonRec (r, args)) _ := st | continue
        unless (sums r).any fun (f, _) => f.ins.length == 1 && args[f.out]? == some (.Unknown v) do continue
        let later := steps.drop (j + 1) |>.any fun
          | .Check (.Rec _ as) _ | .Check (.MutRec _ as) _
          | .SuchThat _ (.Rec _ as) _ | .SuchThat _ (.MutRec _ as) _ =>
            as.any fun a => (varsInConstructorExpr a).contains v
          | _ => false
        if later then
          dv := v :: dv
          for (_, lem) in sums r do
            unless sizeLemmas.contains lem do sizeLemmas := sizeLemmas ++ [lem]
    let trees := build env items
    let body ← treesBody env m.enum dv trees m.weights
    let rel := mkIdent m.key.inductiveName
    let eqDef := mkIdent (totalName m.worker m.enum ++ `eq_def)
    let fwd ← fwdTrees arity m.enum dv ctors trees
    let lawId := mkIdent (lawName m.worker m.enum)
    let mpId := mkIdent (mpName m.worker m.enum)
    let mprId := mkIdent (mprName m.worker m.enum)
    let rhs ← if m.enum then do
        let mut rhs : Term ← `(@$rel $args* ∧ $kont $outTup)
        for (o, ty) in m.outputs.reverse do rhs ← `(Exists fun ($(mkIdent o) : $ty) => $rhs)
        pure rhs
      else `(@$rel $args*)
    -- (no simprocs: the scripts follow the body's shape, which they would simplify away)
    let mpProof ← `(tacticSeq|
      intro h
      set_option simprocs false in
      (rw [$eqDef:ident] at h
       $fwd:tactic))
    -- (←): by structural recursion on the derivation, each constructor its rule's place in the tree
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    let mut cases : Array RecCase := #[]
    for h : i in [:ctors.size] do
      -- the constructor's fields, those a rule draws or searches for named as its schedule names
      -- them (the binder's name, renamed apart as `_rN`), so that the value's witness is the field
      let draws := (items[i]?.map (·.2.1)).getD [] |>.flatMap fun
        | .Unconstrained v _ _ => [v]
        | .SuchThat vs _ _ => vs.map (·.1)
        | _ => []
      let ci ← getConstInfoCtor ctors[i]
      let named ← forallTelescopeReducing ci.type fun xs _ => xs.toList.zipIdx.mapM fun (x, j) => do
        if j < ci.numParams then return none
        let n ← x.fvarId!.getUserName
        return draws.find? (·.toString == (n.appendAfter s!"_r{i}").toString)
      let pats ← named.mapM fun | some v => `($(mkIdent v):ident) | none => `(_)
      let t ← bwdTrees arity m.enum dv trees i (named.filterMap id)
      let tIH ← bwdTrees arity m.enum dv trees i (named.filterMap id) (ih := true)
      cases := cases.push { names := named, script := ← `(tactic|
        set_option simprocs false in
        (rw [$eqDef:ident]
         $tIH:tactic)) }
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | @$(mkIdent ctors[i]) $(pats.toArray)* => by
        set_option simprocs false in
        (rw [$eqDef:ident]
         $t:tactic)))
    let mut mprBs := bs
    for (o, ty) in m.outputs do
      mprBs := mprBs.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent o) : $ty)))
    mprBs := mprBs.push (← `(Lean.Parser.Term.bracketedBinderF| (hr : @$rel $args*)))
    if m.enum then
      mprBs := mprBs.push (← `(Lean.Parser.Term.bracketedBinderF| (hk : $kont $outTup)))
    let mprBody ← `(match hr with $alts:matchAlt*)
    let recursive := !(cert matches .none)
    let mpr ← if recursive then
        `(command| theorem $mprId:ident $mprBs* : $call := $mprBody termination_by structural hr)
      else `(command| theorem $mprId:ident $mprBs* : $call := $mprBody)
    let iff ← if m.enum then
        `(command| theorem $lawId:ident $bs* : $call ↔ $rhs :=
          ⟨$mpId $ins* $kont, fun ⟨$outs,*, hr, hk⟩ => $mprId $ins* $kont $outs* hr hk⟩)
      else `(command| theorem $lawId:ident $bs* : $call ↔ $rhs := ⟨$mpId $ins*, $mprId $ins*⟩)
    iffs := iffs.push iff
    mprs := mprs.push mpr
    let hkId : Ident := ⟨(← `(hk)).raw⟩
    recs := recs.push
      { rel := m.key.inductiveName, enum := m.enum, args := m.args, inputs := m.inputs,
        outputs := m.outputs.map (·.1), total := totalName m.worker m.enum,
        mpr := mprName m.worker m.enum, kont, hk := hkId, cases }
    let stmt ← `($call → $rhs)
    let proof := mpProof
    -- the measures' decreases: a sum by `omega`, a tuple component by component
    -- (`subst_vars` first: a component equal by an equation is then the same term)
    -- (the goal's `sizeOf`s, and a size summary's bound, by their equations; `simp_all` only if
    -- not: it would simplify every hypothesis, the body's among them)
    let dec ← `(tactic| first
      | omega
      | ((try simp only [$[$specs:ident],*] at this); (try simp only [$[$specs:ident],*]); omega)
      | (simp_all only [$[$specs:ident],*]; omega))
    -- (a search's value, bounded by its premise's size summary)
    let mut haves : Array (TSyntax `tactic) := #[]
    for lem in sizeLemmas do
      haves := haves.push (← `(tactic| all_goals (try have := $(mkIdent lem) ‹_›)))
    let sized ← if haves.isEmpty then `(tactic| skip) else `(tactic| ($[$haves]*))
    -- (`subst_vars` only when `omega` alone does not close it: it rewrites every hypothesis)
    -- (a mutual block's obligations come wrapped, `invImage` over a `PSum`: unwrapped first)
    let decBy ← `(Lean.Parser.Termination.decreasingBy| decreasing_by all_goals (try simp_wf); $sized:tactic; all_goals first | omega | (try subst_vars); all_goals first
      | $dec:tactic
      | (apply Prod.Lex.left; $dec:tactic)
      | (apply Prod.Lex.right; first
          | $dec:tactic
          | (apply Prod.Lex.left; $dec:tactic)
          | (apply Prod.Lex.right; $dec:tactic))
      | decreasing_tactic)
    if strong then
      let μ ← match cert, ← certMeasure ms cert f with
        | .structural c, _ => `(sizeOf $(mkIdent m.inputs[c[f]!]!))
        | _, some μ => pure μ
        | _, none => `(0)
      let decS ← `(tactic| first | omega | ($sized:tactic; first | omega | ((try subst_vars); $dec:tactic)))
      let sm : StrongMode := { ih := ihId, index := fun w => ms.findIdx? (·.worker == w), size := ms.size, dec := decS }
      let fwdS ← fwdTrees arity m.enum dv ctors trees sm
      let (pats, as) ← binderNames bs
      strongPs := strongPs.push (← `(∀ $bs*, $μ = $nId → $stmt))
      strongProofs := strongProofs.push (← `(by
        intro $[$pats]* hμ h
        subst hμ
        set_option simprocs false in
        (rw [$eqDef:ident] at h
         $fwdS:tactic)))
      strongProjs := strongProjs.push (mpId, bs, stmt, as)
    match cert, ← certMeasure ms cert f with
    | .structural c, _ =>
      let x := mkIdent m.inputs[c[f]!]!
      defs := defs.push (← `(command| def $w:ident $dbs* : $resTy := $body termination_by structural $x:ident))
      laws := laws.push (← `(command| theorem $mpId:ident $bs* : $stmt := by $proof
          termination_by sizeOf $x:ident
          $decBy:decreasingBy))
    | _, some μ =>
      defs := defs.push (← `(command| def $w:ident $dbs* : $resTy := $body
          termination_by $μ:term
          $decBy:decreasingBy))
      laws := laws.push (← `(command| theorem $mpId:ident $bs* : $stmt := by $proof
          termination_by $μ:term
          $decBy:decreasingBy))
    | _, none =>
      defs := defs.push (← `(command| def $w:ident $dbs* : $resTy := $body))
      laws := laws.push (← `(command| theorem $mpId:ident $bs* : $stmt := by $proof))
    let ibs := m.binders
    if m.enum then
      match m.outputs with
      | [(o, ty)] =>
        insts := insts.push (← `(command| instance $ibs:bracketedBinder* :
            Specimen.TotalFor $ty (fun $(mkIdent o):ident => @$rel $args*) :=
          ⟨$w $ins*, fun $kont => $lawId $ins* $kont⟩))
      | _ =>
        -- several outputs: a producer of their tuple, the relation's arguments its components
        let n := m.outputs.length
        let p := mkIdent `p
        let mut pargs : Array Term := #[]
        for a in m.args do
          match m.outputs.findIdx? (·.1 == a) with
          | some k => pargs := pargs.push (← projTerm p k n)
          | none => pargs := pargs.push (mkIdent a)
        insts := insts.push (← `(command| instance $ibs:bracketedBinder* :
            Specimen.TotalFor $outTy (fun $p:ident => @$rel $pargs*) :=
          ⟨$w $ins*, fun $kont => ($lawId $ins* $kont).trans
             ⟨fun ⟨$outs,*, h₁, h₂⟩ => ⟨$outTup, h₁, h₂⟩, fun ⟨$outTup, h₁, h₂⟩ => ⟨$outs,*, h₁, h₂⟩⟩⟩))
    else
      insts := insts.push (← `(command| instance $ibs:bracketedBinder* : Decidable (@$rel $args*) :=
        decidable_of_iff _ ($lawId $ins*)))
  let block (cs : Array (TSyntax `command)) : TermElabM (Array (TSyntax `command)) := do
    if cs.size > 1 then return #[← `(command| mutual $cs* end)] else return cs
  -- (the enumerators' programs first: a structural block's `brecOn` motive takes its universe from
  -- the first, and a program's type, over its monad, is in `Type 1`)
  defs := (defs.zip ms).filter (·.2.enum) |>.map (·.1) |>.append ((defs.zip ms).filter (!·.2.enum) |>.map (·.1))
  if strong && !strongPs.isEmpty then
    let base := totalName ms[0]!.worker ms[0]!.enum
    let allId := mkIdent (base ++ `mp_all)
    let motId := mkIdent (base ++ `mp_motive)
    let mut conj : Term := strongPs.back!
    for q in strongPs.pop.reverse do conj ← `($q ∧ $conj)
    -- the motive; a step per member, its law at `μn` from the motive below it (a declaration of its
    -- own: the kernel checks them apart); the induction, the steps put together
    -- (a universe-polymorphic block's motive at its universes, named: a reference `mp_motive m` in a
    -- theorem's header would otherwise be at a universe of its own, generalized. The motive's are
    -- the scope's that it uses (`deriveTotals` adds the relations'), in the scope's reverse order.)
    let mut used : Array Name := #[]
    let mut added : List Name := []
    let scopeNames ← getLevelNames
    for m in ms do
      let ii ← getConstInfoInduct m.key.inductiveName
      for p in (Lean.CollectLevelParams.main ii.type {}).params do
        unless used.contains p do used := used.push p
      for p in ii.levelParams do
        unless scopeNames.contains p || added.contains p do added := added ++ [p]
    let order := ((scopeNames ++ added).filter used.contains).reverse
    let lv : Array (TSyntax `level) ← order.toArray.mapM fun u => `(level| $(mkIdent u):ident)
    let mot ← `(command| abbrev $motId:ident ($nId:ident : Nat) : Prop := $conj)
    let motRef : Term ← if lv.isEmpty then `($motId:ident) else `($motId:ident.{$lv,*})
    let mut cmds : Array (TSyntax `command) := #[mot]
    let mut steps : Array Term := #[]
    for h : k in [:strongProofs.size] do
      let stepId := mkIdent (base ++ Name.mkSimple s!"mp_step_{k}")
      cmds := cmds.push (← `(command| theorem $stepId:ident ($nId:ident : Nat)
          ($ihId:ident : ∀ m, m < $nId → $motRef m) : $(strongPs[k]!) := $(strongProofs[k])))
      steps := steps.push (← `($stepId $nId $ihId))
    let body ← if steps.size == 1 then pure steps[0]! else `(⟨$[$steps],*⟩)
    cmds := cmds.push (← `(command| theorem $allId:ident : ∀ $nId:ident : Nat, $motRef $nId :=
      fun $nId:ident => Nat.strongRecOn (motive := $motRef) $nId fun $nId:ident $ihId:ident => $body))
    let mut projs : Array (TSyntax `command) := cmds
    for h : k in [:strongProjs.size] do
      let (mpId, bs, stmt, as) := strongProjs[k]
      let e ← andProj (← `(($allId _))) k strongProjs.size
      projs := projs.push (← `(command| theorem $mpId:ident $bs* : $stmt := $e $as* rfl))
    return { pre := (← block defs) ++ projs, mprs := ← block mprs, post := iffs ++ insts, recs }
  return { pre := (← block defs) ++ (← block laws), mprs := ← block mprs, post := iffs ++ insts, recs }

/-- The block's (←) laws through its relations' recursor, when they are one mutual group: a motive
    per relation (the conjunction of its members' statements), one theorem per constructor (its
    scripts, a recursive premise's case its induction hypothesis), and each member's law the
    recursor at those, projected. Unlike structural recursion on the derivation (`IndPredBelow`'s
    matcher over the whole block), each constructor's proof stands alone. `base` names them. Returns
    whether it applies (the theorems are added, or an error logged, only if so). -/
def mprByRec (rd : Array RecMpr) (base : Name) : TermElabM Bool := do
  let env ← getEnv
  let ns ← getCurrNamespace
  -- (the workers as declared, in the namespace; the new theorems there too)
  let rd := rd.map fun m =>
    { m with total := if env.contains (ns ++ m.total) then ns ++ m.total else m.total, mpr := ns ++ m.mpr }
  let base := ns ++ base
  let rels := rd.toList.map (·.rel) |>.eraseDups
  let some r0 := rels.head? | return false
  let ii ← getConstInfoInduct r0
  let group := ii.all
  unless rels.all group.contains do return false
  let recName := r0 ++ `rec
  let some (.recInfo ri) := env.find? recName | return false
  -- (a worker with an instance its relation does not take, `[DecidableEq α]`: its law is not the
  -- motive's to state)
  for m in rd do
    let some ci := env.find? m.total | return false
    -- (an enumerator's program's own monad's instances aside: the motive binds them)
    let inst ← forallTelescopeReducing ci.type fun xs _ =>
      (xs.extract (if m.enum then 4 else 0) xs.size).anyM fun x => return (← x.fvarId!.getBinderInfo).isInstImplicit
    if inst then return false
  let lvls := ii.levelParams.map Level.param
  let recLvls := if ri.levelParams.length > ii.levelParams.length then levelZero :: lvls else lvls
  let constLvls (n : Name) : MetaM (List Level) := do
    return (← getConstInfo n).levelParams.map Level.param
  -- an enumerator's (←) statement: its monad's binders (with `LawfulHolds`), the predicate `kont`,
  -- `hk : kont outs`, and the goal `Holds (w ins) kont`
  let withEnum {α : Type} (total : Name) (ins outs : Array Expr)
      (k : Array Expr → Expr → Expr → Expr → MetaM α) : MetaM α := do
    let wc := Lean.mkConst total (← constLvls total)
    forallBoundedTelescope (← inferType wc) (some 4) fun gs _ => do
      -- (built by hand, at the outputs' universe: `mkAppM` would look for the `LawfulHolds`
      -- instance among the global ones)
      let w := mkAppN wc (gs ++ ins)
      let outTy := (← inferType w).appArg!
      let u := (← getLevel outTy).dec.getD levelZero
      let lhTy := mkAppN (Lean.mkConst ``Specimen.LawfulHolds [u, u]) gs
      withLocalDecl `inst .instImplicit lhTy fun lh => do
        withLocalDeclD `kont (← mkArrow outTy (mkSort .zero)) fun kont => do
          let tup ← outs.pop.foldrM (fun a acc => mkAppM ``Prod.mk #[a, acc]) outs.back!
          withLocalDeclD `hk (mkApp kont tup) fun hk => do
            let goal := mkAppN (Lean.mkConst ``Specimen.LawfulHolds.Holds [u, u]) ((gs.push lh) ++ #[outTy, w, kont])
            k (gs.push lh) kont hk goal
  -- the motives, as definitions over the parameters
  let motiveNames := (List.range group.length).map fun k => base ++ Name.mkSimple s!"mpr_motive_{k}"
  forallBoundedTelescope ii.type ii.numParams fun params _ => do
    let mut motVals : Array Expr := #[]
    for (r, k) in group.zipIdx do
      let rii ← getConstInfoInduct r
      let rTy ← instantiateForall rii.type params
      let mot ← forallTelescope rTy fun idx _ => do
        let args := params ++ idx
        let major := mkAppN (Lean.mkConst r lvls) args
        withLocalDeclD `h major fun h => do
          let mut stmts : Array Expr := #[]
          for m in rd do
            unless m.rel == r do continue
            let ins := m.inputs.toArray.map fun n => args[m.args.idxOf n]!
            let w := mkAppN (Lean.mkConst m.total (← constLvls m.total)) ins
            if m.enum then
              let outs := m.outputs.toArray.map fun n => args[m.args.idxOf n]!
              stmts := stmts.push (← withEnum m.total ins outs fun gs kont hk goal =>
                mkForallFVars (gs ++ #[kont, hk]) goal)
            else
              stmts := stmts.push (← mkEq w (Lean.mkConst ``Bool.true))
          let conj ← if stmts.isEmpty then pure (Lean.mkConst ``True) else
            stmts.pop.foldrM (fun a acc => mkAppM ``And #[a, acc]) stmts.back!
          mkLambdaFVars (idx.push h) conj
      motVals := motVals.push mot
      let ty ← mkForallFVars params (← inferType mot)
      let value ← mkLambdaFVars params mot
      addDecl (.defnDecl
        { name := motiveNames[k]!, levelParams := ii.levelParams, type := ty, value,
          hints := .abbrev, safety := .safe })
    -- the constructors' theorems, the recursor's minor premises
    let motives := motiveNames.toArray.map fun n => mkAppN (Lean.mkConst n lvls) params
    -- (the minor premises' types with the motives' values, so that they state the members' laws)
    let recApp := mkAppN (Lean.mkConst recName recLvls) (params ++ motVals)
    let recTy ← inferType recApp
    -- (the minor premises' types mention only the parameters: proved outside the telescope)
    let minorTys ← forallBoundedTelescope recTy ri.numMinors fun minors _ =>
      minors.mapM fun x => do Core.betaReduce (← inferType x)
    let minorNames ← do
      let mut out : Array Name := #[]
      let mut j := 0
      for r in group do
        let rii ← getConstInfoInduct r
        let members := rd.filter (·.rel == r)
        for h : ci in [:rii.ctors.length] do
          let minorTy := minorTys[j]!
          let name := base ++ Name.mkSimple s!"mpr_case_{j}"
          let ctor ← getConstInfoCtor rii.ctors[ci]!
          -- the fields as the scripts name them (the same names in every member's), then the
          -- induction hypotheses
          let nFields := ctor.numFields
          -- (one induction hypothesis per field whose type is one of the group's relations)
          let nIH ← forallTelescopeReducing ctor.type fun xs _ => do
            let mut k := 0
            for x in xs.extract ctor.numParams xs.size do
              let t ← whnfR (← inferType x)
              if let some c := t.getAppFn.constName? then
                if group.contains c then k := k + 1
            pure k
          let nAll := nFields + nIH
          let mut fieldNames : Array (Option Name) := Array.replicate nFields none
          for m in members do
            -- (the cases' names cover the constructor's parameters too; the minor binds the fields)
            for (n, fi) in ((m.cases[ci]?.map (·.names)).getD [] |>.drop ctor.numParams).zipIdx do
              if let some v := n then fieldNames := fieldNames.set! fi (some v)
          let mut intros : Array Term := #[]
          for n in fieldNames do
            intros := intros.push (← match n with
              | some v => `($(mkIdent v):ident)
              | none => `(_))
          let mut ihs : Array Ident := #[]
          for t in [:nAll - nFields] do
            let ihn := mkIdent (Name.mkSimple s!"ih_{t}")
            ihs := ihs.push ihn
            intros := intros.push ihn
          let mut tacs : Array (TSyntax `tactic) := #[]
          unless intros.isEmpty do tacs := tacs.push (← `(tactic| intro $[$intros]*))
          -- an induction hypothesis's conjuncts, each a hypothesis
          for ihn in ihs do
            tacs := tacs.push (← `(tactic| try (repeat' (obtain ⟨_, _⟩ := $ihn:ident))))
            tacs := tacs.push (← `(tactic| (try simp only [and_imp] at $ihn:ident)))
          if members.isEmpty then
            tacs := tacs.push (← `(tactic| trivial))
          else
            let one (m : RecMpr) : TermElabM (TSyntax `tactic) := do
              let some c := m.cases[ci]? | `(tactic| fail "no case")
              if m.enum then `(tactic| (intro _ _ _ _ _ $(m.kont):ident $(m.hk):ident; $(c.script):tactic))
              else pure c.script
            if members.size == 1 then
              tacs := tacs.push (← one members[0]!)
            else
              let holes ← members.mapM fun _ => `(?_)
              tacs := tacs.push (← `(tactic| refine ⟨$[$holes],*⟩))
              for m in members do
                tacs := tacs.push (← `(tactic| next => $(← one m):tactic))
          let mvar ← mkFreshExprSyntheticOpaqueMVar minorTy
          let stx ← `(tactic| ($[$tacs]*))
          Term.runTactic mvar.mvarId! stx .term
          let val ← instantiateMVars mvar
          let type ← mkForallFVars params minorTy
          let value ← mkLambdaFVars params val
          addDecl (.thmDecl { name, levelParams := ii.levelParams, type, value })
          out := out.push name
          j := j + 1
      pure out
    -- each member's law: the recursor, projected
    for m in rd do
      let rii ← getConstInfoInduct m.rel
      let members := rd.filter (·.rel == m.rel)
      let some p := members.findIdx? (·.mpr == m.mpr) | continue
      let some (.recInfo rri) := env.find? (m.rel ++ `rec) | return false
      let rTy ← instantiateForall rii.type params
      forallTelescope rTy fun idx _ => do
        let args := params ++ idx
        let major := mkAppN (Lean.mkConst m.rel lvls) args
        withLocalDeclD `hr major fun hr => do
          let minors := minorNames.map fun n => mkAppN (Lean.mkConst n lvls) params
          let mut e := mkAppN (Lean.mkConst (m.rel ++ `rec) recLvls) (params ++ motives ++ minors ++ idx ++ #[hr])
          let _ := rri
          -- the member's conjunct
          let mut q := p
          let mut c := members.size
          while c > 1 do
            if q == 0 then
              e ← mkAppM ``And.left #[e]; c := 1
            else
              e ← mkAppM ``And.right #[e]; q := q - 1; c := c - 1
          let ins := m.inputs.toArray.map fun n => args[m.args.idxOf n]!
          let outs := m.outputs.toArray.map fun n => args[m.args.idxOf n]!
          let pre := params.filter fun x => !ins.contains x && !outs.contains x
          if m.enum then
            withEnum m.total ins outs fun gs kont hk _ => do
              let v := mkAppN e (gs ++ #[kont, hk])
              let xs := gs ++ pre ++ ins ++ #[kont] ++ outs ++ #[hr, hk]
              let type ← mkForallFVars xs (← inferType v)
              let value ← mkLambdaFVars xs v
              addDecl (.thmDecl { name := m.mpr, levelParams := ii.levelParams, type, value })
          else
            let xs := pre ++ ins ++ outs ++ #[hr]
            let ty ← mkForallFVars xs (← mkEq (mkAppN (Lean.mkConst m.total (← constLvls m.total)) ins) (Lean.mkConst ``Bool.true))
            let value ← mkLambdaFVars xs e
            addDecl (.thmDecl { name := m.mpr, levelParams := ii.levelParams, type := ty, value })
    return true

partial def namedTelescope {α} (ty : Expr) (names : List Name) (k : Array Expr → TermElabM α)
    (acc : Array Expr := #[]) : TermElabM α := do
  match ← whnf ty with
  | .forallE _ d b bi =>
    let n := names.getD acc.size (Name.mkSimple s!"arg_{acc.size}")
    withLocalDecl n bi d fun x => namedTelescope (b.instantiate1 x) names k (acc.push x)
  | _ => k acc

/-- A mode's arguments, inputs, outputs with their types, and the inputs' binders, and its outputs'
    universe (their tuple's: `Type l`); or why it has none (a proposition or type output). -/
def modeBinders (key : SpecKey) (argNames : List Name) :
    TermElabM (Except String (List Name × List Name × List (Name × Term) ×
      Array (TSyntax ``Lean.Parser.Term.bracketedBinder) × List Bool × List Name × Level)) := do
  let indInfo ← getConstInfoInduct key.inductiveName
  namedTelescope indInfo.type argNames fun xs => do
    let mut outLevel : Level := levelZero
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
      if key.outputIndices.contains i then
        if ty.isSort then return .error "produces a type"
        outLevel := mkLevelMax' outLevel (← getLevel ty).dec.get!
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
    return .ok (args, inputs, outputs, binders, recs, types, outLevel.normalize)

/-- An `AllValues` instance for the finite type `n` (`Specimen.isFiniteType`), after those of its
    fields' types, unless it has one: each constructor applied to every value of its fields. -/
partial def allValuesCmds (n : Name) (seen : List Name := []) :
    TermElabM (Array (TSyntax `command)) := do
  if n == ``Bool || seen.contains n then return #[]
  if (← Meta.synthInstance? (← mkAppM ``Specimen.AllValues #[.const n []])).isSome then return #[]
  let some (.inductInfo ii) := (← getEnv).find? n | return #[]
  let mut cmds : Array (TSyntax `command) := #[]
  let mut parts : Array Term := #[]
  for c in ii.ctors do
    let ci ← getConstInfoCtor c
    let fields ← forallTelescopeReducing ci.type fun xs _ => xs.toList.mapM fun x => do
      match ← whnf (← inferType x) with
      | .const m [] => pure m
      | _ => throwError "DeriveTotal: {n} is not finite"
    for m in fields do cmds := cmds ++ (← allValuesCmds m (n :: seen))
    let vars := fields.zipIdx.map fun (_, i) => mkIdent (Name.mkSimple s!"a{i}")
    let mut t : Term ← `([$(mkIdent c) $(vars.toArray)*])
    for (m, i) in fields.zipIdx.reverse do
      t ← `((Specimen.AllValues.all (α := $(mkIdent m))).flatMap fun $(mkIdent (Name.mkSimple s!"a{i}")):ident => $t)
    parts := parts.push t
  let mut all : Term ← `([])
  for p in parts.reverse do all ← `($p ++ $all)
  cmds := cmds.push (← `(command| instance : Specimen.AllValues $(mkIdent n) :=
    ⟨$all, fun x => by cases x <;> simp [Specimen.AllValues.complete]⟩))
  return cmds

/-- Each rule's weight in an enumerator's total program: its generator's weight function and
    `specimen.weightModifier`, a recursive rule's at size `specimen.totalWeightSize` (a total program has
    no size of its own) and a base rule's at `0`, as the generator weighs them; at least `1`, so that
    no rule is out of reach. -/
def ruleWeights (key : SpecKey) (indSched : InductiveSchedule) (rules : List Rule) : TermElabM (Array Nat) := do
  let size := specimen.totalWeightSize.get (← getOptions)
  let wf ← Scoring.getActiveWeightFn
  let md ← Scoring.getActiveWeightModifier
  let bundle ← Scoring.getActiveScorerBundle
  let isRecStep : ScheduleStep → Bool := fun
    | .Check (.Rec ..) _ | .Check (.MutRec ..) _ | .SuchThat _ (.Rec ..) _ | .SuchThat _ (.MutRec ..) _ => true
    | _ => false
  let recs := rules.map fun r => r.steps.any isRecStep
  let numRec := (recs.filter id).length
  let numBase := rules.length - numRec
  return (rules.zip recs).toArray.map fun (r, isRec) =>
    let badness := match indSched.ctorStats.find? (·.1 == r.ctor) with
      | some (_, _, _, sc) => Scoring.scaleBadness (bundle.scoreBadness sc)
      | none => 0
    let sz := if isRec then size else 0
    let nrc := Schedules.countSizeConsumingCalls key.inductiveName r.steps
    let base := wf.fn r.ctor key.outputIndices .Generator badness isRec sz numBase numRec nrc
    let w := match md with
      | some e => e.fn base r.ctor key.outputIndices .Generator badness isRec sz numBase numRec nrc
      | none => base
    max 1 w

/-- Derive the total workers of a component's checkers and enumerators that can have them
    (`specimen.emitTotal`). `comp` is the component, each key with its worker's name and schedule;
    `siblings` its call rewriting, as the fuelled workers' code uses it. -/
def deriveTotals (comp : Array (SpecKey × Name × InductiveSchedule))
    (siblings : List (Name × List Nat × Name × DeriveSort)) : CommandElabM Unit := do
  let report := Lean.Option.get (← getOptions) specimen.reportTotal
  let env ← getEnv
  let say (msg : MessageData) : CommandElabM Unit := do if report then logInfo msg
  let mut ms : Array Member := #[]
  let ns ← getCurrNamespace
  for (key, w, indSched) in comp do
    -- (a generator's mode as an enumerator's under `specimen.preferTotal`: the same program, its
    -- `TotalFor`, which callers draw from)
    let gen := key.deriveSort == .Generator && specimen.preferTotal.get (← getOptions)
    let enum := key.deriveSort == .Enumerator || gen
    if !(enum || key.deriveSort == .Checker) || indSched.alreadyExists then continue
    -- (a mode with a total producer already, an enumerator's of the same mode, say)
    if gen then
      if ← liftTermElabM (Specimen.hasTotalInstance { key with deriveSort := .Enumerator }) then continue
    -- (derived already, on demand for an earlier component)
    if env.contains (ns ++ lawName w enum) || env.contains (lawName w enum) then continue
    let what := if enum then "enumerator" else "checker"
    -- (a relation that is a definition, `LT.lt`, derived through what it unfolds to: not here)
    let some (.inductInfo indInfo) := env.find? key.inductiveName | continue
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
    | .ok (args, inputs, outputs, binders, recInputs, types, outLevel) =>
      let weights ← if enum then liftTermElabM (ruleWeights key indSched rules) else pure #[]
      ms := ms.push { key, worker := w, enum, args, inputs, outputs, binders, recInputs, types, rules, outLevel, weights }
  -- the finite types values are drawn from, with their `AllValues` instances derived
  let mut finite : List Name := []
  for m in ms do
    for r in m.rules do
      for st in r.steps do
        if let .Unconstrained _ (.NonRec (n, [])) _ := st then
          if !finite.contains n && (← liftTermElabM (Specimen.isFiniteType n)) then
            finite := n :: finite
            for c in ← liftTermElabM (allValuesCmds n) do
              try elabCommand c catch e => logError e.toMessageData
  -- drop those with an unsupported step, and those that call them, to a fixpoint
  let mut changed := true
  while changed do
    changed := false
    let block := ms.toList.map fun m => (m.worker, m.enum)
    for m in ms do
      let why := m.rules.findSome? fun r => (r.steps.findSome? (unsupported block finite)).map
        (s!"{r.ctor.componentsRev.head!}: " ++ ·)
      if let some why := why then
        say m!"{m.key.inductiveName}{m.key.outputIndices}: no total {if m.enum then "enumerator" else "checker"} ({why})"
        ms := ms.filter (·.worker != m.worker)
        changed := true
        break
  if ms.isEmpty then return
  let names := ms.toList.map fun m => m!"{m.key.inductiveName}{m.key.outputIndices}"
  -- termination by size change, then the certificates Lean checks, cheapest first
  let depth := 2
  -- the size summaries of the relations searched with whose value a recursive call takes (their
  -- lemmas proved first, `SizeSummary`)
  let mut sumMap : Std.HashMap Name (List (SizeSummary.Fact × Name)) := {}
  for m in ms do
    for r in m.rules do
      for (st, j) in r.steps.zipIdx do
        let .SuchThat [(v, _)] (.NonRec (rel, _)) _ := st | continue
        if sumMap.contains rel || rel == ``Eq then continue
        let later := r.steps.drop (j + 1) |>.any fun
          | .Check (.Rec _ as) _ | .Check (.MutRec _ as) _
          | .SuchThat _ (.Rec _ as) _ | .SuchThat _ (.MutRec _ as) _ =>
            as.any fun a => (varsInConstructorExpr a).contains v
          | _ => false
        unless later && (← liftTermElabM (isInductive rel)) do continue
        sumMap := sumMap.insert rel (← SizeSummary.proveFacts rel)
  let sums (r : Name) : List (SizeSummary.Fact × Name) := sumMap.getD r []
  let env ← getEnv
  let calls := blockCalls env ms depth fun r => (sums r).map (·.1)
  -- (structural recursion on parts only: a search's value no larger is not one)
  let partCalls := blockCalls env ms depth
  let arity := ms.map (·.inputs.length)
  let candidates : List SizeChange.Cert ← if calls.isEmpty then pure [.none] else do
    if (← IO.getEnv "SPECIMEN_TOTAL_DUMP").isSome then
      IO.eprintln s!"=== CALLS {ms.toList.map (·.key.inductiveName)}: {repr (calls.map fun c => (c.caller, c.callee, c.m))}"
      for m in ms do
        for r in m.rules do IO.eprintln s!"  {r.ctor}: {r.steps.map ppStep}"
    if SizeChange.terminates depth calls == some false then
      say m!"{names}: no total workers (by size change, some loop of calls decreases no input: \
        the recursion is bounded by no input{if ms.any (·.enum) then ", as for an unbounded output" else ""})"
      return
    let singles := SizeChange.singles arity calls
    -- structural only on inputs of recursive types (the others have no `brecOn`)
    let structural := (SizeChange.singles arity partCalls).filter fun c =>
      (List.range ms.size).all fun f => ms[f]!.recInputs.getD c[f]! false
    let scaled := (SizeChange.scaledCerts arity calls).map fun (c, r, k) => SizeChange.Cert.scaled c r k
    pure <| structural.map .structural ++ singles.map .single ++ scaled ++
      ((SizeChange.sumCert arity calls).map .sum).toList ++
      ((SizeChange.lexCert arity calls).map .lex).toList
  if candidates.isEmpty then
    say m!"{names}: no total workers (terminates by size change, but no sum or lexicographic measure of the inputs decreases)"
    return
  let saved ← get
  let errors (s : Command.State) := (s.messages.toList.filter (·.severity == .error)).length
  let mut why : Array String := #[]
  for cert in candidates do
    let blk ← liftTermElabM (blockCmds env ms cert sums)
    let cmds := blk.pre ++ blk.mprs ++ blk.post
    -- (the commands elaborated: without the structural (←) laws when the recursor's were used)
    let shown (byRec : Bool) := if byRec then blk.pre ++ blk.post else cmds
    -- (`autoImplicit`: a universe-polymorphic relation's levels bind as the binders mention them)
    let opts (o : Options) : Options :=
      ((o.setBool `Elab.async false).setBool `autoImplicit true).setBool `relaxedAutoImplicit true
    let t0 ← IO.monoMsNow
    -- (debugging a big block: Lean's profiler, its report printed before the rollback)
    let profile := (← IO.getEnv "SPECIMEN_TOTAL_PROFILE").isSome && ms.size > 3
    let opts (o : Options) : Options :=
      if profile then ((opts o).setBool `profiler true).set `profiler.threshold (2000 : Nat) else opts o
    let nMsgs := (← get).messages.toList.length
    let timed (tag : String) (k : CommandElabM Unit) : CommandElabM Unit := do
      let tc ← IO.monoMsNow
      k
      if (← IO.getEnv "SPECIMEN_TOTAL_DUMP").isSome && ms.size > 1 then
        IO.eprintln s!"=== TIME {ms.size} members, {certString ms cert}: {tag} {(← IO.monoMsNow) - tc} ms"
    let usedRec ← IO.mkRef false
    -- (the relations' universes declared: a motive's body names them, where no binder binds them)
    let lvlNames ← ms.toList.foldlM (init := ([] : List Name)) fun acc m => do
      return acc ++ ((← getConstInfoInduct m.key.inductiveName).levelParams.filter (!acc.contains ·))
    let scope (sc : Scope) : Scope :=
      { sc with opts := opts sc.opts, levelNames := sc.levelNames ++ lvlNames.filter (!sc.levelNames.contains ·) }
    withScope scope do
      for c in blk.pre do
        timed "command" do try elabCommand c catch e => logError e.toMessageData
      -- (←): through the recursor when the block's relations are one mutual group, else by
      -- structural recursion on the derivation
      let recursive := !(cert matches .none)
      let byRec ← IO.mkRef false
      if recursive && specimen.totalByRecursor.get (← getOptions) then
        timed "mpr-by-recursor" do
          let s ← get
          try
            let ok ← liftTermElabM (mprByRec blk.recs (ms[0]!.worker ++ `total))
            -- (an error logged, not thrown: the structural laws instead)
            if ok && errors (← get) == errors s then byRec.set true else
              if (← IO.getEnv "SPECIMEN_TOTAL_DUMP").isSome then
                for e in ((← get).messages.toList.filter (·.severity == .error)).drop (errors s) |>.take 4 do
                  IO.eprintln s!"=== RECURSOR ERROR {((← e.data.toString).take 1500)}"
              set s
          catch e =>
            if (← IO.getEnv "SPECIMEN_TOTAL_DUMP").isSome then
              IO.eprintln s!"=== RECURSOR FAILED: {(← e.toMessageData.toString).take 600}"
            set s
      let byRec ← byRec.get
      usedRec.set byRec
      unless byRec do
        for c in blk.mprs do
          timed "command" do try elabCommand c catch e => logError e.toMessageData
      for c in blk.post do
        timed "command" do try elabCommand c catch e => logError e.toMessageData
    if profile then
      for msg in (← get).messages.toList.drop nMsgs do
        let t ← msg.data.toString
        if (t.splitOn " took ").length > 1 then IO.eprintln s!"=== PROFILE {t.take 300}"
    if (← IO.getEnv "SPECIMEN_TOTAL_DUMP").isSome then
      IO.eprintln s!"=== ATTEMPT {(ms.toList.take 2).map (·.key.inductiveName)} {certString ms cert}: {(← IO.monoMsNow) - t0} ms"
    let env' ← getEnv
    let ok := errors (← get) == errors saved && ms.all fun m =>
      env'.contains (ns ++ lawName m.worker m.enum) || env'.contains (lawName m.worker m.enum)
    if ok then
      if (← IO.getEnv "SPECIMEN_TOTAL_DUMP").isSome then
        IO.eprintln s!"=== ACCEPTED {ms.toList.map (·.key.inductiveName)} {certString ms cert}"
        -- (the commands' text only on request: printing a big block costs more than proving it)
        if (← IO.getEnv "SPECIMEN_TOTAL_DUMP") == some "full" then
          for c in shown (← usedRec.get) do
            IO.eprintln (← liftCoreM <| PrettyPrinter.ppCommand c).pretty
      for m in ms do
        let t := totalName m.worker m.enum
        let t := if env'.contains (ns ++ t) then ns ++ t else t
        let w := if env'.contains (ns ++ m.worker) then ns ++ m.worker else m.worker
        let visibility := ((Specimen.workerInfo? env' w).map (·.visibility)).getD .global
        modifyEnv (Specimen.specimenTotalWorkerExt.addEntry · (t,
          { sort := if m.enum then .Enumerator else .Checker, rel := m.key.inductiveName,
            outs := if m.enum then m.key.outputIndices else [], visibility }))
      say m!"{names}: total ({certString ms cert})"
      return
    if (← IO.getEnv "SPECIMEN_TOTAL_DUMP").isSome then
      IO.eprintln s!"=== REJECTED {ms.toList.map (·.key.inductiveName)} {certString ms cert}"
      for c in shown (← usedRec.get) do
        let pp ← liftCoreM <| PrettyPrinter.ppCommand c
        IO.eprintln pp.pretty
    let errs := ((← get).messages.toList.filter (·.severity == .error)).drop (errors saved)
    if (← IO.getEnv "SPECIMEN_TOTAL_DUMP").isSome then
      for e in errs do IO.eprintln s!"ERROR {e.pos}: {← e.data.toString}"
    let msgs ← errs.mapM (·.data.toString)
    why := why ++ (msgs.take 3).toArray
    set saved
    -- a missing instance is missing, and a law's script fails, under every certificate (only a
    -- termination proof, `omega`'s, depends on it)
    let certFree (m : String) : Bool :=
      m.startsWith "failed to synthesize" || m.startsWith "Tactic `rfl` failed" ||
        m.startsWith "Tactic `contradiction` failed" || m.startsWith "Tactic failed on all goals" ||
        m.startsWith "Tactic `assumption` failed"
    if msgs.any certFree then break
  say m!"{names}: no total workers (Lean rejected every candidate: {("; ".intercalate why.toList).take 600})"

end Specimen.DeriveTotal
