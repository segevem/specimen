import Specimen.MExp
import Specimen.Schedules
import Specimen.Debug
import Specimen.ModeProperty
import Specimen.FloorCert

/-!
# Deriving a relation's floors

Under `specimen.deriveFloors`, each derived generator worker `W` gets `W.floor : inputs → Nat`, a lower
bound on the least size it can succeed at: over the rules whose input patterns match, the least of one, if the rule
calls the relation again, plus the floors of those calls at their inputs. Only a call on smaller inputs counts (each a variable
bound by the rule's input patterns, or an input passed on): the floor is a recursion on the inputs, linear
in their size, and every other call counts `0`, which keeps it a lower bound. The worker's split then guarantees each call its floor.

Two refinements, tried first (the plain floor above is the fallback):
* *Guards.* A rule's leading equation between what its inputs bind (a literal input index, which
  Specimen checks rather than matches: `h = 0`) restricts it as its patterns do, so a leaf rule no
  longer costs `0` at every input.
* *Total premises* (`specimen.preferTotal`). A rule's leading check that has a `Decidable` instance,
  or search whose premise has a total producer (`TotalFor`), on what its inputs bind, restricts it
  too: at inputs where the check fails, or the premise has no value, the rule does not apply.
* *Relevance.* The floor depends only on some of its inputs: those a rule matches or guards on, and,
  transitively, those passed to such a position of a recursive call. A call counts when the arguments
  at those positions are bound; the others, perhaps values the rule drew, are irrelevant, and the
  floor is called there at its own inputs. So `BST lo k h l`, with `k` drawn, counts by `h`.
-/

open Lean Meta Elab Term

namespace Specimen.DeriveFloors

open Schedules MExp

/-- The variables a constructor expression mentions. -/
partial def ctorExprVars : ConstructorExpr → List Name
  | .Unknown u => [u]
  | .Ctor _ args | .FuncApp _ args | .TyCtor _ args => args.flatMap ctorExprVars
  | _ => []

/-- A rule's leading step, as its floor reads it: a match on what is bound, or an equation between
    what is bound, required to hold (`true`) or to fail. -/
inductive Lead where
  | mtch (explicit : Explicit) (scrutinee : Name) (pattern : Pattern)
  | guard (lhs rhs : ConstructorExpr) (holds : Bool)
  /-- A check a total checker decides, required to hold (`true`) or to fail. -/
  | decided (hyp : HypothesisExpr) (holds : Bool)
  /-- A search, for `v`, of a premise with a total producer: some value must satisfy it. -/
  | nonEmpty (v : Name) (ty : Option ConstructorExpr) (hyp : HypothesisExpr)

/-- What a floor may read of a rule's premises: which checks have total checkers, and which searches'
    premises, for which variable, total producers. -/
structure Known where
  checks : List HypothesisExpr := []
  searches : List (HypothesisExpr × Name) := []

/-- A rule's leading matches (and, with `guards`, equations) on its inputs, with what they bind and
    which of those are smaller than the inputs. A check the floor cannot read is passed over: leaving
    a restriction out keeps the floor a lower bound. -/
def readLeads (guards : Bool) (inputs : List Name) (steps : List ScheduleStep) (known : Known := {}) :
    Array Lead × List Name × List Name := Id.run do
  let mut bound := inputs
  let mut smaller : List Name := []
  let mut ls : Array Lead := #[]
  for step in steps do
    match step with
    | .Match explicit scrutinee pattern =>
      unless bound.contains scrutinee do break
      ls := ls.push (.mtch explicit scrutinee pattern)
      bound := bound ++ patternVars pattern
      smaller := smaller ++ patternVars pattern
    | .Check (.NonRec (n, args)) holds =>
      if guards && n == ``Eq && args.length ≥ 2 then
        let lhs := args[args.length - 2]!
        let rhs := args[args.length - 1]!
        if (ctorExprVars lhs ++ ctorExprVars rhs).all bound.contains then
          ls := ls.push (.guard lhs rhs holds)
      else if guards && known.checks.contains (n, args) && (args.flatMap ctorExprVars).all bound.contains then
        ls := ls.push (.decided (n, args) holds)
    | .Check .. => pure ()
    | .SuchThat [(v, ty)] (.NonRec (n, args)) _ =>
      -- (the last lead: what follows reads the value searched, which the floor does not fix)
      if guards && known.searches.contains ((n, args), v) &&
          ((args.flatMap ctorExprVars).filter (· != v)).all bound.contains then
        ls := ls.push (.nonEmpty v ty (n, args))
      break
    | _ => break
  return (ls, bound, smaller)

/-- A pattern, as the term it matches. -/
partial def patToCE : Pattern → ConstructorExpr
  | .UnknownPattern u => .Unknown u
  | .CtorPattern c ps => .Ctor c (ps.map patToCE)
  | .LitPattern l => .Lit l

/-- `e` with the variable `x` replaced by `t`. -/
partial def substCE (x : Name) (t : ConstructorExpr) : ConstructorExpr → ConstructorExpr
  | .Unknown u => if u == x then t else .Unknown u
  | .Ctor c as => .Ctor c (as.map (substCE x t))
  | .FuncApp f as => .FuncApp f (as.map (substCE x t))
  | .TyCtor f as => .TyCtor f (as.map (substCE x t))
  | e => e

/-- The recursive calls of a rule: their arguments, at the floor's inputs. -/
def recCalls (steps : List ScheduleStep) : List (List ConstructorExpr) :=
  steps.filterMap fun
    | .Unconstrained _ (.Rec _ args) _ => some args
    | .SuchThat _ (.Rec _ args) _ => some args
    | _ => none

/-- The input positions the floor depends on (see the module docstring), or every position. -/
def relevantInputs (inputs : List Name) (rules : List (List ScheduleStep)) (known : Known := {}) :
    List Nat := Id.run do
  let posOf (v : Name) : Option Nat := inputs.idxOf? v
  let mut rel : List Nat := []
  for steps in rules do
    let (ls, _, _) := readLeads true inputs steps known
    for l in ls do
      let vs := match l with
        | .mtch _ s _ => [s]
        | .guard lhs rhs _ => ctorExprVars lhs ++ ctorExprVars rhs
        | .decided (_, args) _ => args.flatMap ctorExprVars
        | .nonEmpty v _ (_, args) => (args.flatMap ctorExprVars).filter (· != v)
      for v in vs do
        if let some i := posOf v then
          unless rel.contains i do rel := rel ++ [i]
  -- what a recursive call takes at a relevant position, transitively
  let mut changed := true
  while changed do
    changed := false
    for steps in rules do
      for args in recCalls steps do
        for j in rel do
          for v in ctorExprVars (args.getD j (.Lit (.natVal 0))) do
            if let some i := posOf v then
              unless rel.contains i do
                rel := rel ++ [i]; changed := true
  return rel

/-- The floor's definition, refined (`refined`: guards and relevance) or plain. -/
def floorCmd (indSched : InductiveSchedule) (w : Name) (inputs : List Name)
    (allBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (refined : Bool)
    (wf : Bool := false) (siblings : List SpecKey := []) (certified : Bool := false) :
    TermElabM (Array (TSyntax `command)) := do
  let key := indSched.key
  let floorId := mkIdent (w ++ `floor)
  let env ← getEnv
  let rules := (indSched.baseSchedules ++ indSched.recSchedules).map (·.2.1)
  -- (`specimen.preferTotal`) the premises a total checker or producer decides
  let mut known : Known := {}
  if refined && specimen.preferTotal.get (← getOptions) && specimen.emitTotal.get (← getOptions) then
    for steps in rules do
      for st in steps do
        -- (not a premise of the component's own relations: the worker calls its sibling for it, not
        -- a total producer, which the floor's guard would then not be about)
        let sib (n : Name) := siblings.any (·.inductiveName == n)
        match st with
        | .Check (.NonRec (n, args)) _ =>
          if n != ``Eq && !sib n && !known.checks.contains (n, args) &&
              (← Specimen.hasTotalInstanceAt { inductiveName := n, outputIndices := [], deriveSort := .Checker } args) then
            known := { known with checks := known.checks ++ [(n, args)] }
        | .SuchThat [(v, _)] (.NonRec (n, args)) _ =>
          if let some i := args.idxOf? (.Unknown v) then
            if (args.filter (· == .Unknown v)).length == 1 && !sib n && !known.searches.contains ((n, args), v) &&
                (← Specimen.hasTotalInstanceAt { inductiveName := n, outputIndices := [i], deriveSort := .Enumerator } args) then
              known := { known with searches := known.searches ++ [((n, args), v)] }
        | _ => pure ()
  let rel := (if refined then relevantInputs inputs rules known else List.range inputs.length).mergeSort
  let binders := rel.toArray.filterMap fun j => allBinders[j]?
  let mut costs : Array (TSyntax `term) := #[]
  -- (`certified`) the rules left out, each as its conclusion's inputs and its cost with every call
  let mut certs : Array (List ConstructorExpr × Nat × List (List ConstructorExpr)) := #[]
  for steps in rules do
    let (ls, bound, smaller) := readLeads refined inputs steps known
    let sized := countSizeConsumingCalls key.inductiveName steps
    let callOk (args : List ConstructorExpr) : Bool :=
      let relArgs := rel.filterMap fun j => args[j]?
      relArgs.all (fun a => (ctorExprVars a).all bound.contains) &&
        relArgs.any (fun a => (ctorExprVars a).any smaller.contains)
    -- A rule with a call on an input not smaller than its own is left out, its bound certified
    -- below: only rules whose leads are matches, whose conclusion is then a term in what they bind.
    if certified && (recCalls steps).any (!callOk ·) && ls.all (fun | .mtch .. => true | _ => false) then
      let mut concl : List ConstructorExpr := rel.map fun j => .Unknown (inputs.getD j `x)
      let mut calls := (recCalls steps).map fun args => rel.map fun j => args.getD j (.Unknown inputs[j]!)
      for l in ls do
        if let .mtch _ x p := l then
          concl := concl.map (substCE x (patToCE p))
          calls := calls.map (·.map (substCE x (patToCE p)))
      certs := certs.push (concl, (if sized > 0 then 1 else 0), calls)
      continue
    let mut cost : TSyntax `term ← if sized > 0 then `(1) else `(0)
    for args in recCalls steps do
      -- Only a call on smaller inputs counts: its relevant arguments bound by the rule's inputs, one
      -- of them inside a pattern. The floor is then a recursion on the inputs, and a call at the
      -- inputs the rule was called at (a successor rule) counts `0`, which keeps it a lower bound.
      let relArgs := rel.filterMap fun j => args[j]?
      let ok := if refined then
          relArgs.all (fun a => (ctorExprVars a).all bound.contains) &&
          relArgs.any (fun a => (ctorExprVars a).any smaller.contains)
        else
          let vs := args.filterMap fun | .Unknown u => some u | _ => none
          vs.length == args.length && vs.all bound.contains && vs.any smaller.contains
      unless ok do continue
      let mut argStx : Array (TSyntax `term) := #[]
      for j in rel do
        let a := args.getD j (.Unknown inputs[j]!)
        let (stx, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit a) .Generator).run #[]
        argStx := argStx.push stx
      cost ← `($cost + $floorId $argStx*)
    let mut body : TSyntax `term ← `(some $cost)
    for l in ls.reverse do
      match l with
      | .mtch explicit scrutinee pattern =>
        let lhs ← compilePattern explicit pattern
        body ← if irrefutableErased env pattern then
            `(match $(mkIdent scrutinee):ident with | $lhs => $body)
          else
            `(match $(mkIdent scrutinee):ident with | $lhs => $body | _ => none)
      | .guard lhs rhs holds =>
        let (l, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit lhs) .Generator).run #[]
        let (r, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit rhs) .Generator).run #[]
        body ← if holds then `(if $l = $r then $body else none) else `(if $l = $r then none else $body)
      | .decided (n, args) holds =>
        let as ← args.toArray.mapM fun a => do
          let (stx, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit a) .Generator).run #[]
          pure stx
        let h ← `(@$(mkIdent n) $as*)
        body ← if holds then `(if $h then $body else none) else `(if $h then none else $body)
      | .nonEmpty v ty (n, args) =>
        let as ← args.toArray.mapM fun a => do
          let (stx, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit a) .Generator).run #[]
          pure stx
        let lam ← match ty with
          | some t => do
            let (tStx, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit t) .Generator).run #[]
            `(fun ($(mkIdent v) : $tStx) => @$(mkIdent n) $as*)
          | none => `(fun $(mkIdent v):ident => @$(mkIdent n) $as*)
        body ← `(if Specimen.TotalFor.nonempty (P := $lam) = true then $body else none)
    costs := costs.push body
  -- Named, not quoted: `minFloor` is not imported here, so a quoted reference would not resolve.
  let minFloor := mkIdent (Name.mkStr3 "Specimen" "SizeSplit" "minFloor")
  let argsId := mkIdent (w ++ `floorArgs)
  let relStx : Array (TSyntax `term) ← rel.toArray.mapM fun j => `($(Syntax.mkNumLit (toString j)))
  let relIds : Array Ident := rel.toArray.filterMap fun j => inputs[j]?.map mkIdent
  -- Well-founded recursion on the relevant inputs (`wf`), where Lean cannot state the structural
  -- recursion's equations (several matches on one input, say).
  let defCmd ← if wf && !relIds.isEmpty then
      let mut measure : TSyntax `term ← `($(relIds.back!))
      for x in relIds.pop.reverse do measure ← `(($x, $measure))
      `(command| def $floorId:ident $binders:bracketedBinder* : Nat := $minFloor [$costs,*]
          termination_by $measure:term)
    else `(command| def $floorId:ident $binders:bracketedBinder* : Nat := $minFloor [$costs,*])
  -- (`certified`) each rule left out, its bound on the floor: at its conclusion's inputs, the floor
  -- is at most its cost, every call counted
  let mut certCmds : Array (TSyntax `command) := #[]
  let mut i := 0
  for (concl, c, calls) in certs do
    let toStx (a : ConstructorExpr) : TermElabM (TSyntax `term) := do
      let (stx, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit a) .Generator).run #[]
      pure stx
    let lhs ← concl.toArray.mapM toStx
    let mut rhs : TSyntax `term ← `($(Syntax.mkNumLit (toString c)))
    for args in calls do
      let as ← args.toArray.mapM toStx
      rhs ← `($rhs + $floorId $as*)
    let vars := ((concl ++ calls.flatten).flatMap ctorExprVars).eraseDups
    let vs := vars.toArray.map mkIdent
    let certId := mkIdent (w ++ `floor ++ Name.mkSimple s!"cert_{i}")
    -- (in line, not as a task: a certificate that fails must fail the candidate, which is checked for
    -- errors as soon as it is elaborated)
    certCmds := certCmds.push (← `(command| set_option Elab.async false in
      theorem $certId:ident : ∀ {$vs*}, $floorId $lhs* ≤ $rhs := by
        intros; floor_cert $floorId:ident))
    i := i + 1
  return #[defCmd, ← `(command| def $argsId:ident : List Nat := [$relStx,*])] ++ certCmds

/-- The floor function `w.floor` for the schedule `indSched`, with `w.floorArgs`, the input positions
it takes, as candidates to try in turn (refined, then plain), or `none` where the relation has type
parameters. Its fallback, the constant `0` at every input, is the second component. -/
def floorCmds (indSched : InductiveSchedule) (w : Name) (siblings : List SpecKey := []) :
    TermElabM (Option (Array (Array (TSyntax `command)) × Array (TSyntax `command))) := do
  let key := indSched.key
  let indInfo ← getConstInfoInduct key.inductiveName
  forallTelescopeReducing indInfo.type fun xs _ => do
    let argNames := (List.range xs.size).map fun i => indSched.argNames.getD i (Name.mkSimple s!"arg_{i}")
    let mut binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
    let mut inputs : List Name := []
    for i in [:xs.size] do
      let ty ← inferType xs[i]!
      if ty.isSort then return none
      if key.outputIndices.contains i then continue
      let n := argNames[i]!
      inputs := inputs ++ [n]
      binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent n) : $(← PrettyPrinter.delab ty))))
    -- (the rules with calls on inputs not smaller left out, each certified: `floor_cert`; tried first,
    -- and only where some rule is left out)
    let certified ← floorCmd indSched w inputs binders true (siblings := siblings) (certified := true)
    let refined ← floorCmd indSched w inputs binders true (siblings := siblings)
    let refinedWF ← floorCmd indSched w inputs binders true (wf := true) (siblings := siblings)
    let plain ← floorCmd indSched w inputs binders false
    let floorId := mkIdent (w ++ `floor)
    let argsId := mkIdent (w ++ `floorArgs)
    let all : Array (TSyntax `term) ← (List.range inputs.length).toArray.mapM fun j =>
      `($(Syntax.mkNumLit (toString j)))
    let fallback := #[← `(command| def $floorId:ident $binders:bracketedBinder* : Nat := 0),
      ← `(command| def $argsId:ident : List Nat := [$all,*])]
    let cands := if certified.size > 2 then #[certified, refined, refinedWF, plain] else #[refined, refinedWF, plain]
    return some (cands, fallback)

end Specimen.DeriveFloors
