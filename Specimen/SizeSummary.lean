import Lean

/-!
# Size summaries

A **size summary** of a relation `R` is a bound on one argument's `sizeOf` by others': a fact
`R a₀ … aₙ → sizeOf aⱼ ≤ Σ_{i ∈ S} sizeOf aᵢ + c`, true of every derivation. A search whose output
feeds a recursive call (`SortsTo axs axs'`, then a call on `axs'`) terminates by one: the output is
no larger than the input it was found from.

The facts are inferred, Houdini-style (Flanagan–Leino): every candidate (each argument bounded by each
other one, and by all the others together, at each constant in `[-2, 2]`) is assumed, and one that
some constructor does not preserve, its recursive premises assumed to satisfy the candidates, is
weakened (its constant raised) or dropped, to a fixpoint. The check reads each constructor's
`sizeOf_spec` equations (exact), the summaries of its premises' relations, and, for a function the
relation applies (`Map.make atys`), a bound the user gives (`@[specimen_size]`):
`sizeOf (f x₁ … xₖ) ≤ Σ sizeOf xᵢ + c`. Each fact used becomes a lemma, `R.specimen_size_j_S`,
proved by structural recursion on the derivation and `omega`, which checks what the analysis did.
-/

open Lean Meta Elab Command

namespace Specimen.SizeSummary

/-- A bound on a function's result's `sizeOf`: `sizeOf (f x₁ … xₖ) ≤ sizeOf xᵢ + … + c`, for the
    size summaries of the relations that apply `f`. -/
initialize sizeAttr : TagAttribute ←
  registerTagAttribute `specimen_size
    "a bound `sizeOf (f x …) ≤ sizeOf x + … + c` on a function's result, for Specimen's size summaries"

/-- `sizeOf aⱼ ≤ Σ_{i ∈ ins} sizeOf aᵢ + c`, over a relation's arguments (its parameters too). -/
structure Fact where
  out : Nat
  ins : List Nat
  c : Int
  deriving BEq, Repr, Inhabited

/-- The lemma of `rel`'s fact `f`, as derived in module `mod`: the module in the name, as a worker's is,
    so that two modules that do not import each other (both deriving for the same relation) declare
    different lemmas, and a module importing both can. -/
def Fact.lemmaName (rel : Name) (f : Fact) (mod : Name) : Name :=
  let site := (toString mod).map fun c => if c == '.' then '_' else c
  rel ++ Name.mkSimple s!"specimen_size_{f.out}_{"_".intercalate (f.ins.map toString)}__{site}"

/-- A linear form in `sizeOf`s: each atom stands for the `sizeOf` of a term (or, under `natAtom`, a
    natural number). -/
structure Lin where
  coeffs : List (Expr × Int) := []
  const : Int := 0
  deriving Inhabited

def Lin.coeff (l : Lin) (a : Expr) : Int := ((l.coeffs.find? (·.1 == a)).map (·.2)).getD 0

def Lin.add (l m : Lin) : Lin := Id.run do
  let mut cs := l.coeffs
  for (a, k) in m.coeffs do
    if cs.any (·.1 == a) then cs := cs.map fun (b, j) => if b == a then (b, j + k) else (b, j)
    else cs := cs ++ [(a, k)]
  return { coeffs := cs.filter (·.2 != 0), const := l.const + m.const }

def Lin.scale (k : Int) (l : Lin) : Lin :=
  { coeffs := l.coeffs.map fun (a, j) => (a, k * j), const := k * l.const }

def Lin.atom (a : Expr) : Lin := { coeffs := [(a, 1)] }
def Lin.num (n : Int) : Lin := { const := n }

/-- `a ≤ b` (on `Nat`, `LE.le`): its sides. -/
def leSides? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LE.le 4 then some (e.appFn!.appArg!, e.appArg!) else none

/-- An opaque natural number, as an atom. -/
def natAtom (e : Expr) : Expr := mkApp (mkConst `Specimen.SizeSummary.natAtom) e

/-- A use of a user's bound in a fact's check: the lemma and its instantiated arguments. -/
abbrev Use := Name × Array Expr

/-- The `[specimen_size]` lemmas, by the function their left side applies. -/
def userLemmas (f : Name) : MetaM (List Name) := do
  let env ← getEnv
  let mut names : Array Name := (sizeAttr.ext.getState env).toList.toArray
  for i in [:env.header.moduleNames.size] do
    names := names ++ sizeAttr.ext.getModuleEntries env i
  let mut out := []
  for n in names do
    let some ci := env.find? n | continue
    let head ← forallTelescopeReducing ci.type fun _ ty => do
      match leSides? ty with
      | some (lhs, _) =>
        if lhs.isAppOfArity ``SizeOf.sizeOf 3 then pure lhs.appArg!.getAppFn.constName? else pure none
      | none => pure none
    if head == some f then out := n :: out
  return out

mutual
/-- A right side of `sizeOf_spec` or of a user's bound, as a linear form. -/
partial def linOfNat (upper : Bool) (uses : IO.Ref (List Use)) (e : Expr) : MetaM Lin := do
  let e := e.consumeMData
  if let some n := e.nat? then return .num n
  if let some n := e.rawNatLit? then return .num n
  if e.isAppOfArity ``HAdd.hAdd 6 then
    return (← linOfNat upper uses e.appFn!.appArg!).add (← linOfNat upper uses e.appArg!)
  if e.isAppOfArity ``SizeOf.sizeOf 3 then return ← linOf upper uses e.appArg!
  return .atom (natAtom e)

/-- `sizeOf e` as a linear form: exactly, by the constructors' `sizeOf_spec`, or (`upper`) bounded
    above, also by the user's bounds. -/
partial def linOf (upper : Bool) (uses : IO.Ref (List Use)) (e : Expr) : MetaM Lin := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``id 2 then return ← linOf upper uses e.appArg!
  if (← whnfR (← inferType e)).isConstOf ``Nat then
    if let some n := e.nat? then return .num n
    if let some n := e.rawNatLit? then return .num n
  let some c := e.getAppFn.constName? | return .atom e
  let env ← getEnv
  let rhs? : Option Expr ← do
    if env.isConstructor c && env.contains (c ++ `sizeOf_spec) then
      try
        let thm ← mkConstWithFreshMVarLevels (c ++ `sizeOf_spec)
        let (_, _, ty) ← forallMetaTelescopeReducing (← inferType thm)
        let some (_, lhs, rhs) := ty.eq? | pure none
        if lhs.isAppOfArity ``SizeOf.sizeOf 3 && (← isDefEq lhs.appArg! e) then
          pure (some (← instantiateMVars rhs))
        else pure none
      catch _ => pure none
    else pure none
  if let some rhs := rhs? then return ← linOfNat upper uses rhs
  if upper then
    for lem in ← userLemmas c do
      try
        let thm ← mkConstWithFreshMVarLevels lem
        let (mvs, _, ty) ← forallMetaTelescopeReducing (← inferType thm)
        let some (lhs, rhs) := leSides? ty | continue
        if lhs.isAppOfArity ``SizeOf.sizeOf 3 && (← isDefEq lhs.appArg! e) then
          let rhs ← instantiateMVars rhs
          uses.modify ((lem, ← mvs.mapM instantiateMVars) :: ·)
          return ← linOfNat upper uses rhs
      catch _ => pure ()
  return .atom e
end

/-- How far `l` exceeds `r`: by atom and by constant. -/
def excess (l r : Lin) : Int :=
  max 0 (l.const - r.const) + l.coeffs.foldl (fun acc (a, k) => acc + max 0 (k - r.coeff a)) 0

/-- `l ≤ r` for every value of the atoms, given upper bounds `ub` on some: coefficient by
    coefficient, after replacing atoms of `l` in excess by their bounds. A bounded search: at each
    step the two replacements that leave the least excess, to depth `fuel`. -/
partial def leq (ub : List (Expr × Lin)) (l r : Lin) (fuel : Nat := 6) : Bool :=
  excess l r == 0 || match fuel with
    | 0 => false
    | fuel + 1 =>
      let steps := l.coeffs.flatMap fun (a, k) =>
        if k > r.coeff a && k > 0 then
          (ub.filter (·.1 == a)).map fun (_, bl) => (l.add (Lin.scale (-k) (.atom a))).add (Lin.scale k bl)
        else []
      let best := (steps.toArray.qsort fun x y => excess x r < excess y r).toList.take 2
      best.any fun l' => leq ub l' r fuel

/-- A relation's arguments a fact is about: those that are values (not types, instances or proofs). -/
def valueArgs (rel : Name) : MetaM (List Nat) := do
  let some (.inductInfo ii) := (← getEnv).find? rel | return []
  forallTelescopeReducing ii.type fun xs _ => do
    let mut out := []
    for h : i in [:xs.size] do
      let ty ← inferType xs[i]
      if !(← isProp ty) && !(← whnfR ty).isSort && (← isClass? ty).isNone then out := out ++ [i]
    return out

/-- `summaries`' answers, by relation. -/
initialize cache : IO.Ref (Std.HashMap Name (List Fact)) ← IO.mkRef {}

/-- Whether `f` holds of constructor `ctor` of `rel`, given `facts` for its premises' relations (its
    own, for a recursive premise). Returns the user's bounds it used. -/
def checkCtor (rel : Name) (facts : Name → List Fact) (ctor : Name) (f : Fact) :
    MetaM (Option (List Use)) := do
  let ci ← getConstInfoCtor ctor
  forallTelescopeReducing ci.type fun xs concl => do
    let uses ← IO.mkRef []
    let args := concl.getAppArgs
    -- upper bounds on the premises' outputs, by their relations' facts
    let mut ub : List (Expr × Lin) := []
    for x in xs do
      let ty ← whnfR (← inferType x)
      let some r := ty.getAppFn.constName? | continue
      unless (← isInductive r) && (← isProp ty) do continue
      let rargs := ty.getAppArgs
      for g in facts r do
        let some o := rargs[g.out]? | continue
        let o := o.consumeMData
        let o := if o.isAppOfArity ``id 2 then o.appArg! else o
        unless o.isFVar do continue
        let mut b : Lin := .num g.c
        for i in g.ins do
          let some a := rargs[i]? | continue
          b := b.add (← linOf true uses a)
        ub := ub ++ [(o, b)]
    let some lhs := args[f.out]? | return none
    let l ← linOf true uses lhs
    let mut r : Lin := .num f.c
    for i in f.ins do
      let some a := args[i]? | return none
      r := r.add (← linOf false uses a)
    if leq ub l r then return some (← uses.get) else return none

/-- The size facts of `rel`, by Houdini: candidates weakened or dropped until every constructor
    preserves them. A relation mutually inductive with another has none (yet). -/
partial def summaries (rel : Name) (visiting : List Name := []) : MetaM (List Fact) := do
  if let some fs := (← cache.get)[rel]? then return fs
  if visiting.contains rel then return []
  -- (a relation that is a definition, `LT.lt`: no constructors to read facts off)
  let some (.inductInfo ii) := (← getEnv).find? rel | return []
  if ii.all.length > 1 then return []
  let vals ← valueArgs rel
  -- the premises' relations' facts, first
  let mut others : Std.HashMap Name (List Fact) := {}
  for c in ii.ctors do
    let ci ← getConstInfoCtor c
    let rs ← forallTelescopeReducing ci.type fun xs _ => xs.toList.filterMapM fun x => do
      let ty ← whnfR (← inferType x)
      let some r := ty.getAppFn.constName? | return none
      if r != rel && (← isInductive r) && (← isProp ty) then return some r else return none
    for r in rs do
      unless others.contains r do others := others.insert r (← summaries r (rel :: visiting))
  let mut cands : List Fact := []
  for j in vals do
    let rest := vals.filter (· != j)
    let sets := rest.map ([·]) ++ (if rest.length ≥ 2 then [rest] else [])
    for s in sets do cands := cands ++ [{ out := j, ins := s, c := -2 }]
  let mut changed := true
  let mut rounds := 0
  while changed && rounds < 64 do
    changed := false
    rounds := rounds + 1
    let cur := cands
    let facts (r : Name) : List Fact := if r == rel then cur else others.getD r []
    let mut next : List Fact := []
    for f in cur do
      let ok ← ii.ctors.allM fun c => return (← checkCtor rel facts c f).isSome
      if ok then next := next ++ [f]
      else
        changed := true
        if f.c < 2 then next := next ++ [{ f with c := f.c + 1 }]
    cands := next
  -- of a bound by all the others, keep it only when no single one bounds
  let fs := cands.filter fun f => f.ins.length == 1 ||
    !cands.any fun g => g.out == f.out && g.ins.length == 1
  cache.modify (·.insert rel fs)
  return fs

/-! ## The lemmas -/

/-- The facts of each relation whose lemma is proved, with the lemma. -/
initialize proved : IO.Ref (Std.HashMap Name (List (Fact × Name))) ← IO.mkRef {}

/-- The constructors a term applies, for their `sizeOf_spec`. -/
def ctorsIn (e : Expr) : MetaM (List Name) := do
  let env ← getEnv
  return e.foldConsts [] fun c acc => if env.isConstructor c && !acc.contains c then c :: acc else acc

/-- Rename a telescope's variables (the relation's arguments `a₀ …`, a constructor's fields `x₀ …`)
    so that terms over them print as the emitted binders name them. -/
def withNames {α} (xs : Array Expr) (names : Array Name) (k : MetaM α) : MetaM α := do
  let mut lctx ← getLCtx
  for (x, n) in xs.zip names do lctx := lctx.setUserName x.fvarId! n
  withLCtx lctx (← getLocalInstances) k

/-- The lemmas of `rel`'s facts `fs` (those of its premises' relations proved first): one theorem
    each, by structural recursion on the derivation; each constructor's case `have`s its premises'
    facts and the user's bounds it uses, then `simp only [sizeOf_spec …]` and `omega`. -/
def lemmaCmds (rel : Name) (fs : List Fact) : MetaM (Array (TSyntax `command)) := do
  let mod ← getMainModule
  let ii ← getConstInfoInduct rel
  let recursive ← ii.ctors.anyM fun c => do
    let ci ← getConstInfoCtor c
    forallTelescopeReducing ci.type fun xs _ => xs.anyM fun x => do
      return (← whnfR (← inferType x)).getAppFn.constName? == some rel
  let factsOf (r : Name) : MetaM (List (Fact × Name)) := do
    if r == rel then return fs.map fun f => (f, f.lemmaName rel mod)
    return ((← proved.get)[r]?).getD []
  let mut cmds := #[]
  for f in fs do
    let (bs, stmt) : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) × Term ←
        forallTelescopeReducing ii.type fun xs _ => do
      let names := (List.range xs.size).toArray.map fun i => Name.mkSimple s!"a{i}"
      withNames xs names do
        let mut bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
        for (x, n) in xs.zip names do
          let ty ← PrettyPrinter.delab (← inferType x)
          if (← isClass? (← inferType x)).isSome then
            bs := bs.push (← `(Lean.Parser.Term.bracketedBinderF| [$(mkIdent n) : $ty]))
          else bs := bs.push (← `(Lean.Parser.Term.bracketedBinderF| {$(mkIdent n) : $ty}))
        let call ← `(@$(mkIdent rel) $(names.map (mkIdent ·))*)
        bs := bs.push (← `(Lean.Parser.Term.bracketedBinderF| (h : $call)))
        let sz (i : Nat) : MetaM Term := `(sizeOf $(mkIdent names[i]!))
        let mut rhs : Term ← `(0)
        let mut first := true
        for i in f.ins do
          rhs ← if first then sz i else `($rhs + $(← sz i))
          first := false
        let lhs ← sz f.out
        let stmt ← if f.c ≥ 0 then
            `($lhs ≤ $rhs + $(Syntax.mkNumLit (toString f.c)))
          else `($lhs + $(Syntax.mkNumLit (toString (-f.c))) ≤ $rhs)
        pure (bs, stmt)
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for c in ii.ctors do
      let ci ← getConstInfoCtor c
      let alt ← forallTelescopeReducing ci.type fun xs concl => do
        let names := (List.range xs.size).toArray.map fun i =>
          if i < ci.numParams then Name.mkSimple s!"a{i}" else Name.mkSimple s!"x{i}"
        withNames xs names do
          let mut tacs : Array (TSyntax `tactic) := #[]
          -- the premises' facts
          for h : i in [:xs.size] do
            let ty ← whnfR (← inferType xs[i])
            let some r := ty.getAppFn.constName? | continue
            unless (← isInductive r) && (← isProp ty) do continue
            for (_, lem) in ← factsOf r do
              tacs := tacs.push (← `(tactic| have := $(mkIdent lem) $(mkIdent names[i]!)))
          -- the user's bounds the check used
          let mut specs : List Name := []
          for e in concl.getAppArgs.toList ++ (← xs.toList.mapM inferType) do
            for k in ← ctorsIn e do
              if (← getEnv).contains (k ++ `sizeOf_spec) && !specs.contains (k ++ `sizeOf_spec) then
                specs := specs ++ [k ++ `sizeOf_spec]
          let uses ← IO.mkRef ([] : List Use)
          for a in concl.getAppArgs do
            let _ ← linOf true uses a
          for x in xs do
            let ty ← whnfR (← inferType x)
            if (← isProp ty) then for a in ty.getAppArgs do let _ ← linOf true uses a
          for (lem, as) in (← uses.get).eraseDups do
            let ci' ← getConstInfo lem
            let explicit ← forallTelescopeReducing ci'.type fun ys _ => ys.mapM fun y => do
              return (← y.fvarId!.getBinderInfo).isExplicit
            let mut targs : Array Term := #[]
            for (a, ex) in as.zip explicit do
              targs := targs.push (← if ex then PrettyPrinter.delab a else `(_))
            tacs := tacs.push (← `(tactic| have := @$(mkIdent lem) $targs*))
          let specIds := (specs ++ [``sizeOf_nat]).toArray.map mkIdent
          tacs := tacs.push (← `(tactic| (try simp only [$[$specIds:ident],*] at *)))
          tacs := tacs.push (← `(tactic| omega))
          let pats ← (List.range xs.size).toArray.mapM fun i =>
            if i < ci.numParams then `(_) else `($(mkIdent names[i]!):ident)
          let seq ← `(tactic| ($[$tacs]*))
          `(Lean.Parser.Term.matchAltExpr| | @$(mkIdent c) $pats* => by $seq:tactic)
      alts := alts.push alt
    let name := mkIdent (`_root_ ++ f.lemmaName rel mod)
    let body ← `(match h with $alts:matchAlt*)
    let cmd ← if recursive then
        `(command| theorem $name:ident $bs* : $stmt := $body termination_by structural h)
      else `(command| theorem $name:ident $bs* : $stmt := $body)
    cmds := cmds.push cmd
  if recursive && cmds.size > 1 then return #[← `(command| mutual $cmds* end)] else return cmds

/-- Prove the lemmas of `rel`'s facts (and first of its premises' relations'), each block in a
    transaction: a block Lean rejects is retried fact by fact, and the facts not proved are dropped.
    Returns the proved facts. -/
partial def proveFacts (rel : Name) (visiting : List Name := []) : CommandElabM (List (Fact × Name)) := do
  let mod ← getMainModule
  if let some ps := (← proved.get)[rel]? then return ps
  if visiting.contains rel then return []
  let fs ← liftTermElabM (summaries rel)
  if fs.isEmpty then
    proved.modify (·.insert rel [])
    return []
  -- the premises' relations first
  let ii ← getConstInfoInduct rel
  for c in ii.ctors do
    let ci ← getConstInfoCtor c
    let rs ← liftTermElabM <| forallTelescopeReducing ci.type fun xs _ => xs.toList.filterMapM fun x => do
      let ty ← whnfR (← inferType x)
      let some r := ty.getAppFn.constName? | return none
      if r != rel && (← isInductive r) && (← isProp ty) then return some r else return none
    for r in rs do let _ ← proveFacts r (rel :: visiting)
  let env ← getEnv
  -- (proved already, in an earlier module)
  if fs.all fun f => env.contains (f.lemmaName rel mod) then
    let ps := fs.map fun f => (f, f.lemmaName rel mod)
    proved.modify (·.insert rel ps)
    return ps
  let attempt (fs : List Fact) : CommandElabM Bool := do
    let saved ← get
    let errors (s : Command.State) := (s.messages.toList.filter (·.severity == .error)).length
    let cmds ← liftTermElabM (lemmaCmds rel fs)
    let opts (o : Options) : Options := (o.setBool `Elab.async false).setBool `linter.unusedSimpArgs false
    withScope (fun sc => { sc with opts := opts sc.opts }) do
      for c in cmds do
        try elabCommand c catch e => logError e.toMessageData
    let env' ← getEnv
    if errors (← get) == errors saved && fs.all fun f => env'.contains (f.lemmaName rel mod) then
      return true
    if (← IO.getEnv "SPECIMEN_TOTAL_DUMP").isSome then
      IO.eprintln s!"=== SIZE LEMMAS REJECTED {rel}"
      for c in cmds do IO.eprintln (← liftCoreM <| PrettyPrinter.ppCommand c).pretty
      for e in ((← get).messages.toList.filter (·.severity == .error)).drop (errors saved) do
        IO.eprintln s!"ERROR {e.pos}: {← e.data.toString}"
    set saved
    return false
  let mut ok : List Fact := []
  if ← attempt fs then ok := fs
  else
    for f in fs do
      if ← attempt [f] then ok := ok ++ [f]
  let ps := ok.map fun f => (f, f.lemmaName rel mod)
  proved.modify (·.insert rel ps)
  return ps

end Specimen.SizeSummary
