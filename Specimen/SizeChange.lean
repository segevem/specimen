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
  deriving Inhabited, Repr

/-- Each member's input decreasing on every call, by `sizeOf`: candidates, at most `limit`. -/
def singles (arity : Array Nat) (calls : List Call) (limit : Nat := 16) : List (Array Nat) := Id.run do
  let ok (c : Call) (p q : Nat) : Bool := match entry c p q with
    | some e => e.weight ≥ 1
    | none => false
  let cands : Array (List Nat) := arity.mapIdx fun f n =>
    (List.range n).filter fun p => calls.all fun c => c.caller != f || c.callee != f || ok c p p
  let mut partials : List (Array Nat) := [#[]]
  for f in [:arity.size] do
    partials := (partials.flatMap fun acc => cands[f]!.map acc.push).take 256
  return (partials.filter fun asg => calls.all fun c => ok c asg[c.caller]! asg[c.callee]!).take limit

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

end Specimen.SizeChange
