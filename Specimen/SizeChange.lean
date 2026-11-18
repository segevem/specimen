import Specimen.Schedules
import Specimen.SizeSummary

/-!
# Size-change termination, and the measures Lean checks

The termination analysis behind the total workers (`Specimen.DeriveTotal`), after Agda's
(Abel–Altenkirch's call matrices, with Ben-Amram's weights).

* A **call** from `f` to `g` is a matrix: entry `(i, j)` relates `f`'s input `i` to the argument `g`
  receives at `j`. A weight `k` says the argument is at most the input less `k` constructors (`k ≥ 1` a
  strict decrease, `k = 0` no growth, `k < 0` growth by at most `-k`); `ident` that it *is* the input.
  No entry is unknown. Weights are capped at `±depth`, so there are finitely many matrices.
* The calls are closed under composition (weights add along a path; of two paths, the stronger). The
  block **terminates** if every idempotent loop `f → f` decreases some input strictly on its
  diagonal: then every infinite call sequence would make some input decrease infinitely often.

That verdict needs no measure, but Lean does. So a **certificate** is extracted from the calls, the
cheapest Lean checks first: one input decreasing structurally on every call; one input whose
`sizeOf` decreases; a sum of inputs' `sizeOf`s, none growing and one shrinking on every call; a
lexicographic tuple of them, each call equal on a prefix and decreasing after it. A block that
terminates without any of these keeps its fuelled workers. The analysis need not be exact: Lean
checks the certificate, and a wrong one is rolled back.
-/

open Lean Schedules

namespace Specimen.SizeChange

/-- What a call knows about one argument, against one input. -/
structure Entry where
  weight : Int
  /-- The argument is the input itself. -/
  ident : Bool
  deriving BEq, Repr, Inhabited

/-- The stronger of two facts about one argument. -/
def Entry.best (a b : Entry) : Entry :=
  if a.weight > b.weight then a else if b.weight > a.weight then b else { a with ident := a.ident || b.ident }

/-- A call from member `caller` to member `callee`: `m[i][j]` for the caller's input `i` and the
    callee's input `j`. -/
structure Call where
  caller : Nat
  callee : Nat
  m : Array (Array (Option Entry))
  deriving BEq, Repr, Inhabited

def cap (depth : Nat) (w : Int) : Int := max (-(depth : Int)) (min depth w)

/-- `a` then `b`. -/
def Call.comp (depth : Nat) (a b : Call) : Call := Id.run do
  let rows := a.m.size
  let cols := (b.m[0]?.map (·.size)).getD 0
  let mut m : Array (Array (Option Entry)) := Array.replicate rows (Array.replicate cols none)
  for i in [:rows] do
    for k in [:cols] do
      let mut e : Option Entry := none
      for j in [:b.m.size] do
        match a.m[i]![j]?.join, b.m[j]![k]?.join with
        | some x, some y =>
          let z : Entry := { weight := cap depth (x.weight + y.weight), ident := x.ident && y.ident }
          e := some (match e with | some e' => e'.best z | none => z)
        | _, _ => pure ()
      m := m.set! i (m[i]!.set! k e)
  return { caller := a.caller, callee := b.callee, m }

/-- The calls closed under composition, or `none` past `limit` of them. -/
def closure (depth : Nat) (calls : List Call) (limit : Nat := 4000) : Option (List Call) := Id.run do
  let mut all := calls.eraseDups
  let mut frontier := all
  while !frontier.isEmpty do
    let mut next : List Call := []
    for a in all do
      for b in frontier do
        for (x, y) in [(a, b), (b, a)] do
          if x.callee == y.caller then
            let c := x.comp depth y
            unless all.contains c || next.contains c do next := c :: next
    all := all ++ next
    frontier := next
    if all.length > limit then return none
  return some all

/-- Agda's criterion: every idempotent loop decreases some input on its diagonal. -/
def terminates (depth : Nat) (calls : List Call) : Option Bool := do
  let cl ← closure depth calls
  return cl.all fun c =>
    c.caller != c.callee || c.comp depth c != c ||
      (List.range c.m.size).any fun i => match c.m[i]![i]?.join with
        | some e => e.weight ≥ 1
        | none => false

def entry (c : Call) (i j : Nat) : Option Entry := (c.m[i]?.bind (·[j]?)).join

/-- How a block's workers terminate, as Lean is told. -/
inductive Cert where
  /-- No member calls a member. -/
  | none
  /-- An input of each member, decreasing structurally. -/
  | structural (inputs : Array Nat)
  /-- An input of each member, its `sizeOf` decreasing. -/
  | single (inputs : Array Nat)
  /-- Inputs of each member, the sum of their `sizeOf`s decreasing. -/
  | sum (inputs : Array (List Nat))
  /-- Inputs of each member (`none`: the constant `0`), lexicographically. -/
  | lex (inputs : Array (List (Option Nat)))
  /-- An input of each member, `scale * sizeOf x + rank`: every call's input no larger, a call that
      does not shrink it to a member of lower rank. -/
  | scaled (inputs : Array Nat) (ranks : Array Nat) (scale : Nat)
  deriving Inhabited, Repr

/-- Each member's candidate inputs, pruned to arc consistency: an input stays only if every call
    from the member (to it) has a candidate of the callee (caller) that `ok` relates it to. -/
def consistent (arity : Array Nat) (calls : List Call) (ok : Call → Nat → Nat → Bool) :
    Array (List Nat) := Id.run do
  let mut cands : Array (List Nat) := arity.map List.range
  let mut changed := true
  while changed do
    changed := false
    for c in calls do
      if c.caller == c.callee then
        let keep := cands[c.caller]!.filter fun p => ok c p p
        if keep.length != cands[c.caller]!.length then
          cands := cands.set! c.caller keep
          changed := true
      else
        let keepF := cands[c.caller]!.filter fun p => cands[c.callee]!.any (ok c p ·)
        if keepF.length != cands[c.caller]!.length then
          cands := cands.set! c.caller keepF
          changed := true
        let keepG := cands[c.callee]!.filter fun q => cands[c.caller]!.any (ok c · q)
        if keepG.length != cands[c.callee]!.length then
          cands := cands.set! c.callee keepG
          changed := true
  return cands

/-- Each member's input decreasing on every call, by `sizeOf`: candidates, at most `limit`. -/
def singles (arity : Array Nat) (calls : List Call) (limit : Nat := 16) : List (Array Nat) := Id.run do
  let ok (c : Call) (p q : Nat) : Bool := match entry c p q with
    | some e => e.weight ≥ 1
    | none => false
  let cands := consistent arity calls ok
  let mut partials : List (Array Nat) := [#[]]
  for f in [:arity.size] do
    partials := (partials.flatMap fun acc => cands[f]!.map acc.push).take 256
  return (partials.filter fun asg => calls.all fun c => ok c asg[c.caller]! asg[c.callee]!).take limit

/-- An input of each member and ranks: every call's argument no larger than the caller's input, one
    that is not smaller (a search's output, by a size summary, say) to a member of lower rank. The
    ranks are the longest paths of such calls (none may form a cycle), the scale one more than the
    highest, so that a call that shrinks its input decreases the measure whatever the ranks. -/
def scaledCerts (arity : Array Nat) (calls : List Call) (limit : Nat := 8) :
    List (Array Nat × Array Nat × Nat) := Id.run do
  let wt (c : Call) (p q : Nat) : Option Int :=
    (entry c p q).bind fun e => if e.weight ≥ 0 then some e.weight else none
  let cands := consistent arity calls fun c p q => match wt c p q with
    | some w => c.caller != c.callee || w ≥ 1
    | none => false
  let mut partials : List (Array Nat) := [#[]]
  for f in [:arity.size] do
    partials := (partials.flatMap fun acc => cands[f]!.map acc.push).take 256
  let mut out := []
  for asg in partials do
    unless calls.all fun c => (wt c asg[c.caller]! asg[c.callee]!).isSome do continue
    let flat := calls.filter fun c => wt c asg[c.caller]! asg[c.callee]! == some 0
    if flat.isEmpty then continue
    let mut rank : Array Nat := Array.replicate arity.size 0
    let mut stable := false
    let mut rounds := 0
    while !stable && rounds ≤ arity.size do
      stable := true
      rounds := rounds + 1
      for c in flat do
        if rank[c.caller]! < rank[c.callee]! + 1 then
          rank := rank.set! c.caller (rank[c.callee]! + 1)
          stable := false
    unless stable do continue
    out := out ++ [(asg, rank, rank.foldl max 0 + 1)]
    if out.length ≥ limit then break
  return out

/-- Inputs of each member whose `sizeOf`s sum decreases on every call: start from every input with a
    known relation, drop those a call does not bound by one of the caller's, and check what is left
    shrinks. The callee's arguments must come from distinct inputs of the caller. -/
def sumCert (arity : Array Nat) (calls : List Call) : Option (Array (List Nat)) := Id.run do
  let mut S : Array (List Nat) := arity.map List.range
  let mut changed := true
  while changed do
    changed := false
    for c in calls do
      for q in S[c.callee]! do
        let bounded := S[c.caller]!.any fun p => match entry c p q with
          | some e => e.weight ≥ 0
          | none => false
        unless bounded do
          S := S.set! c.callee (S[c.callee]!.erase q)
          changed := true
  if S.any (·.isEmpty) then return none
  -- every call: an injective assignment of the callee's inputs to the caller's, none growing, one shrinking
  for c in calls do
    let mut used : List Nat := []
    let mut strict := false
    for q in S[c.callee]! do
      let cands := (S[c.caller]!.filter fun p => !used.contains p).filterMap fun p =>
        (entry c p q).bind fun e => if e.weight ≥ 0 then some (p, e.weight) else none
      match cands.foldl (fun (acc : Option (Nat × Int)) x => match acc with
          | some a => if x.2 > a.2 then some x else some a
          | none => some x) none with
      | some (p, w) =>
        used := p :: used
        if w ≥ 1 then strict := true
      | none => return none
    -- an input of the caller left out also counts as a decrease, when the callee's are all matched
    unless strict || S[c.caller]!.any (fun p => !used.contains p) do return none
  return some S

/-- A lexicographic certificate of at most `maxLen` components (as Lean's `GuessLex` would find, but
    here before elaborating): at each component every pending call is equal (the argument is the
    input) or decreasing, and some decrease. -/
partial def lexCert (arity : Array Nat) (calls : List Call) (maxLen : Nat := 3) :
    Option (Array (List (Option Nat))) :=
  go calls (arity.map fun _ => []) maxLen
where
  go (pending : List Call) (acc : Array (List (Option Nat))) (left : Nat) :
      Option (Array (List (Option Nat))) := Id.run do
    if pending.isEmpty then return some acc
    if left == 0 then return none
    -- each member's choice at this component: an input, or the constant
    let choices : Array (List (Option Nat)) := arity.map fun n => (List.range n).map some ++ [none]
    let mut partials : List (Array (Option Nat)) := [#[]]
    for f in [:arity.size] do
      partials := (partials.flatMap fun a => choices[f]!.map a.push).take 512
    for asg in partials do
      let rel (c : Call) : Option Bool :=  -- some true: decreasing, some false: equal, none: neither
        match asg[c.caller]!, asg[c.callee]! with
        | none, none => some false
        | some p, some q => match entry c p q with
          | some e => if e.weight ≥ 1 then some true else if e.ident then some false else none
          | none => none
        | _, _ => none
      if pending.all (rel · |>.isSome) then
        let rest := pending.filter (rel · == some false)
        if rest.length < pending.length then
          if let some r := go rest (acc.mapIdx fun f l => l ++ [asg[f]!]) (left - 1) then
            return some r
    return none

/-! ## Calls, read off schedules -/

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
partial def argOrigin (orig : Std.HashMap Name (List (Nat × Int × Bool))) (types : List Name) :
    ConstructorExpr → List (Nat × Int × Bool)
  | .Unknown v => (orig[v]?.getD []).map fun (i, d, exact) => (i, d, exact && d == 0)
  -- (`id e`, which a rule writes to fix a mode, is `e`)
  | .FuncApp ``id args => match args.getLast? with
    | some a => argOrigin orig types a
    | none => []
  | .Ctor _ args =>
    -- a constructor's type arguments (the relation's type parameters) are not parts of the value
    let os := (args.filter fun a => (varsInConstructorExpr a).any (!types.contains ·)).map
      (argOrigin orig types)
    match os with
    | [] => []
    | o :: _ =>
      -- an input every part is part of, and the least depth below it, less this constructor
      (o.map (·.1)).eraseDups.filterMap fun i =>
        let ds := os.map fun l => (l.filter (·.1 == i)).map (·.2.1)
        if ds.any (·.isEmpty) then none
        else some (i, (ds.map fun d => d.foldl max (d.head!)).foldl min (ds.head!.head!) - 1, false)
  | _ => []

/-- `e` with each variable matched against a pattern replaced by it, and each variable by the
    representative of the variables an equation made equal to it. -/
partial def expandCE (shape : Std.HashMap Name ConstructorExpr) (rep : Std.HashMap Name Name)
    (fuel : Nat) : ConstructorExpr → ConstructorExpr
  | .Unknown v =>
    match fuel, shape[v]? with
    | fuel + 1, some e => expandCE shape rep fuel e
    | _, _ => .Unknown ((rep[v]?).getD v)
  | .Ctor c args =>
    -- (a pattern leaves out a constructor's type arguments, an expression has them)
    .Ctor c ((args.filter fun | .TyCtor .. | .Hole | .CSort _ => false | _ => true).map
      (expandCE shape rep fuel))
  | .TyCtor c args => .TyCtor c (args.map (expandCE shape rep fuel))
  | .FuncApp ``id args => match args.getLast? with
    | some a => expandCE shape rep fuel a
    | none => .FuncApp ``id []
  | .FuncApp f args => .FuncApp f (args.map (expandCE shape rep fuel))
  | e => e

/-- A rule's calls: the callee, and for each of its arguments the caller's inputs it is a part of, how
    many constructors below each, and whether it is that input. -/
def ruleCalls (env : Environment) (inputs types : List Name) (steps : List ScheduleStep)
    (sums : Name → List SizeSummary.Fact := fun _ => []) :
    List (Name × List (List (Nat × Int × Bool))) := Id.run do
  -- each variable's inputs, how far below each, and whether it is a part of it (not only no larger)
  let mut orig : Std.HashMap Name (List (Nat × Int × Bool)) := {}
  for (x, i) in inputs.zipIdx do orig := orig.insert x [(i, 0, true)]
  -- what each matched variable is, and which variables an equation made one
  let mut shape : Std.HashMap Name ConstructorExpr := {}
  let mut rep : Std.HashMap Name Name := {}
  let mut calls := []
  for step in steps do
    match step with
    | .Match _ s p =>
      shape := shape.insert s (constructorExprOfPattern p)
      for (i, d, exact) in orig[s]?.getD [] do
        for (v, k) in patDepths env p 0 do
          orig := orig.insert v ((orig[v]?.getD []) ++ [(i, d + k, exact)])
    -- a search's output bounded by an argument, by a size summary of its relation (`SizeSummary`)
    | .SuchThat vs (.NonRec (r, args)) _ =>
      for f in sums r do
        let [i] := f.ins | continue
        let some (.Unknown v) := args[f.out]? | continue
        unless vs.any (·.1 == v) do continue
        let some a := args[i]? | continue
        for (i0, w, _) in argOrigin orig types a do
          orig := orig.insert v ((orig[v]?.getD []) ++ [(i0, w - f.c, false)])
    -- an equation between variables: each is a part of what the other is
    | .Check (.NonRec (``Eq, args)) true =>
      match args.reverse with
      | .Unknown v :: .Unknown u :: _ =>
        let ou := orig[u]?.getD []
        let ov := orig[v]?.getD []
        orig := (orig.insert u (ou ++ ov)).insert v (ov ++ ou)
        let r := (rep[u]?).getD u
        rep := (rep.insert v r).insert u r
        rep := rep.fold (init := rep) fun acc k r' => if r' == v then acc.insert k r else acc
      | _ => pure ()
    | .Check (.Rec f args) _ | .Check (.MutRec f args) _
    | .SuchThat _ (.Rec f args) _ | .SuchThat _ (.MutRec f args) _ =>
      -- an argument rebuilding an input (given the equations) is that input
      let same (a : ConstructorExpr) (i : Nat) : Bool :=
        expandCE shape rep 32 a == expandCE shape rep 32 (.Unknown inputs[i]!)
      calls := calls ++ [(f, args.map fun a =>
        let os := argOrigin orig types a
        let eq := (List.range inputs.length).filter (same a)
        os.filter (fun (i, _, _) => !eq.contains i) ++ eq.map fun i => (i, (0 : Int), true))]
    | _ => pure ()
  return calls


/-- A mode's calls to itself, as call matrices over its inputs (`types`: those that are type
    parameters, not parts of a value). Calls to other modes are left out. -/
def selfCalls (env : Environment) (sched : InductiveSchedule) (types : List Name) (depth : Nat := 2) :
    List Call := Id.run do
  let outs := sched.key.outputIndices
  let inputs := (sched.argNames.zipIdx.filter fun (_, i) => !outs.contains i).map (·.1)
  let mut out : List Call := []
  for (_, (steps, _)) in sched.baseSchedules ++ sched.recSchedules do
    -- (only the calls to itself: a schedule's `Rec`, not its `MutRec`s)
    let own := steps.filter fun
      | .Check (.MutRec ..) _ | .SuchThat _ (.MutRec ..) _ | .Unconstrained _ (.MutRec ..) _ => false
      | _ => true
    for (_, args) in ruleCalls env inputs types own do
      let mut mat : Array (Array (Option Entry)) := Array.replicate inputs.length (Array.replicate inputs.length none)
      for (os, j) in args.zipIdx do
        for (i, d, ident) in os do
          if i < inputs.length && j < inputs.length then
            let e : Entry := { weight := cap depth d, ident }
            mat := mat.set! i (mat[i]!.set! j (some (match mat[i]![j]! with
              | some e' => e'.best e
              | none => e)))
      out := { caller := 0, callee := 0, m := mat } :: out
  return out

/-- Whether a mode's recursion on itself terminates by size change on its inputs (or it has none). -/
def selfTerminates (env : Environment) (sched : InductiveSchedule) (types : List Name) : Bool :=
  let calls := selfCalls env sched types
  calls.isEmpty || terminates 2 calls != some false

end Specimen.SizeChange
