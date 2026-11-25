import Specimen.Schedules
import Specimen.SizeChange
import Specimen.TotalFor

/-!
# Properties of derived modes

A **mode property** is a fact about each derived mode (a relation at an output pattern, as a
generator, enumerator or checker), computed from the mode's chosen schedules and the properties of
the modes they use: a dataflow analysis over the mode graph. It is solved bottom-up over the graph's
strongly connected components, by iteration to a fixpoint within each, and stored on the mode's memo
entry (`InductiveSchedule.props`), where the scorer, `DeriveTotal` and the proofs read it.

A property is given by the values a mode can take, what a step contributes from the values of the
modes it uses, how a schedule's steps and a mode's constructors combine, and where a cycle's
iteration starts (`unknown`): at the top for a greatest fixpoint (finiteness: a cycle is finite unless
something makes it not), at the bottom for a least one (productivity, floors).

The values are those of the schedules the search **chose**. A property that also steers the search
(`guidesSearch`: finiteness, which the score ranks first) asks whether *some* schedule has it; the
search answers that itself, its best schedule having the property exactly when some candidate it
explores does, so the solver only re-runs the searches of the modes whose dependencies' values
changed (in the deriver, which owns the search).
-/

open Lean Meta Schedules

namespace Specimen

/-- A property of derived modes. -/
structure ModeProperty (α : Type) [BEq α] [TypeName α] where
  name : Name
  /-- The value of a mode not known yet (not derived, or in progress), and the start of a cycle's
      iteration: the top for a greatest fixpoint, the bottom for a least. -/
  unknown : α
  /-- A mode served by an instance of its own, or whose head is not a relation. -/
  given : SpecKey → MetaM α
  /-- A mode that could not be derived. -/
  failed : α
  /-- A step's value, from the values of the modes it uses (`dep`). -/
  step : (dep : SpecKey → MetaM α) → ScheduleStep → MetaM α
  /-- A schedule's value from its steps'. -/
  sched : List α → α
  /-- A mode's value from its constructors'. -/
  ctors : List α → α
  /-- A refinement by the whole mode (finiteness: its recursion terminates by size change). -/
  mode : InductiveSchedule → α → MetaM α := fun _ a => pure a
  /-- Whether the search for schedules reads this property, and so needs its searches re-run when a
      dependency's value changes (`solve` evaluates; the deriver re-runs). -/
  guidesSearch : Bool := false

namespace ModeProperty

variable {α : Type} [BEq α] [TypeName α] (P : ModeProperty α)

/-- The modes a step uses, keyed as the memo keys them. -/
def stepDeps (st : ScheduleStep) : List SpecKey :=
  (collectNonRecDeps [st]).filterMap fun d =>
    if d.kind == .relation || d.kind == .checker then
      some { inductiveName := d.inductiveName, outputIndices := d.outputIndices, deriveSort := d.deriveSort }
    else none

/-- The stored value of a mode, if computed. -/
def stored (s : InductiveSchedule) : Option α :=
  (s.props.lookup P.name).bind fun v => v.val.get? α

/-- A mode's value from its memo entry, by `dep` for the modes it uses (`none`: not yet stored). -/
def ofEntry (dep : SpecKey → MetaM α) (key : SpecKey) (e? : Option MemoEntry) : MetaM α := do
  unless ← isInductive key.inductiveName do return ← P.given key
  match e? with
  | some (.done s) =>
    if s.alreadyExists then return ← P.given key
    let mut cs : Array α := #[]
    for (_, (steps, _)) in s.baseSchedules ++ s.recSchedules do
      let vs ← steps.mapM fun st => P.step (fun k => if k == key then pure P.unknown else dep k) st
      cs := cs.push (P.sched vs)
    P.mode s (P.ctors cs.toList)
  | some (.failed _) => return P.failed
  | _ => return P.unknown

/-- The value of `key`, read from the memo: stored, or the value of a mode not known yet. -/
def read (memo : Std.HashMap SpecKey MemoEntry) (key : SpecKey) : MetaM α := do
  unless ← isInductive key.inductiveName do return ← P.given key
  match memo[key]? with
  | some (.done s) =>
    if s.alreadyExists then return ← P.given key
    return (P.stored s).getD P.unknown
  | some (.failed _) => return P.failed
  | _ => return P.unknown

/-- Store `v` as `key`'s value. -/
def store (memo : IO.Ref (Std.HashMap SpecKey MemoEntry)) (key : SpecKey) (v : α) : IO Unit :=
  memo.modify fun m => match m[key]? with
    | some (.done s) =>
      m.insert key (.done { s with props := (P.name, ⟨Dynamic.mk v⟩) :: s.props.filter (·.1 != P.name) })
    | _ => m

/-- Solve `P` over the modes `keys` of the memo: component by component, in dependency order, each
    to a fixpoint from `unknown` (its members' values read from the iteration, every other mode's
    from the memo), storing each value on its entry. Returns the modes whose value changed. -/
def solve (memo : IO.Ref (Std.HashMap SpecKey MemoEntry)) (keys : List SpecKey) : MetaM (List SpecKey) := do
  let m₀ ← memo.get
  let mut changed : List SpecKey := []
  for comp in computeSpecSCC keys m₀ do
    let mut vals : Std.HashMap SpecKey α := comp.foldl (fun acc k => acc.insert k P.unknown) {}
    let mut stable := false
    let mut rounds := 0
    while !stable && rounds ≤ comp.length + 1 do
      stable := true
      rounds := rounds + 1
      let m ← memo.get
      for k in comp do
        let dep (d : SpecKey) : MetaM α := do
          match vals[d]? with
          | some v => pure v
          | none => P.read m d
        let v ← P.ofEntry dep k m[k]?
        if !(vals[k]? == some v) then
          vals := vals.insert k v
          stable := false
    let m ← memo.get
    for k in comp do
      let v := vals[k]?.getD P.unknown
      let old := match m[k]? with | some (.done s) => P.stored s | _ => none
      if !(old == some v) then changed := k :: changed
      P.store memo k v
  return changed

end ModeProperty

/-! ## Finiteness -/

/-- A premise's argument as an expression, if it has no variable: a type argument at a use site. -/
partial def groundExpr? : ConstructorExpr → MetaM (Option Expr)
  | .Ctor n as | .TyCtor n as | .FuncApp n as => do
    let mut es : Array Expr := #[]
    for a in as do
      let some e ← groundExpr? a | return none
      es := es.push e
    return some (mkAppN (← mkConstWithFreshMVarLevels n) es)
  | .Lit l => return some (.lit l)
  | .CSort l => return some (.sort l)
  | _ => return none

/-- Whether `key` has a total instance: `Decidable` for a checker, `TotalFor` for an enumerator (of
    the tuple of its outputs, for several). At a use site, `args` are the premise's arguments: its
    type arguments, where they have no variable, are fixed, so that an instance a polymorphic
    relation's needs of them (`DecidableEq α`, say) is found; every other argument is left opaque. -/
def hasTotalInstanceAt (key : SpecKey) (siteArgs : List ConstructorExpr) : MetaM Bool := do
  -- (debugging: `SPECIMEN_KEYLEVEL_TOTALS`, the lookup at any types, as before site lookups)
  let siteArgs := if (← IO.getEnv "SPECIMEN_KEYLEVEL_TOTALS").isSome then [] else siteArgs
  let synthOpaque (ty : Expr) : MetaM Bool := do
    let ty ← instantiateMVars ty
    withNewMCtxDepth do return (← synthInstance? ty).isSome
  -- (`TotalFor ty p` built by hand: its universe unified with `ty`'s, which `mkAppM` will not leave open)
  let enumAny (ty p : Expr) : MetaM Expr := do
    let v ← mkFreshLevelMVar
    unless ← isDefEq (← inferType ty) (mkSort (.succ v)) do throwError "not a type"
    return mkApp2 (.const ``Specimen.TotalFor [v]) ty p
  try
    withNewMCtxDepth do
      let info ← getConstInfo key.inductiveName
      let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
      let mut t : Expr := .const key.inductiveName lvls
      let arity := (← getComponentsOfArrowType info.type).size - 1
      let mut args : Array Expr := #[]
      for i in List.range arity do
        let mv ← mkFreshExprMVar (some (← inferType t).bindingDomain!)
        -- (a type argument of the site's, if it is ground and fits)
        if siteArgs.length == arity then
          if (← whnfD (← inferType mv)).isSort then
            if let some e ← groundExpr? siteArgs[i]! then
              discard <| isDefEq mv e
        -- (an instance argument, once the types it is about are fixed: synthesized, so that a check of
        -- `@LT.lt Nat ?inst a b` finds `Nat.decLt`)
        if (← isClass? (← instantiateMVars (← inferType mv))).isSome then
          let ty ← instantiateMVars (← inferType mv)
          unless ty.hasExprMVar do
            if let some inst ← synthInstance? ty then discard <| isDefEq mv inst
        args := args.push mv
        t := .app t mv
      match key.deriveSort, key.outputIndices with
      | .Checker, [] => synthOpaque (← mkAppM ``Decidable #[t])
      | .Enumerator, is@(_ :: _) =>
        let tys ← is.toArray.mapM fun i => inferType args[i]!
        let mut ty := tys.back!
        for t' in tys.pop.reverse do ty ← mkAppM ``Prod #[t', ty]
        let p ← withLocalDeclD `p ty fun p => do
          let mut a := args
          let mut rest := p
          for h : k in [:is.length] do
            let v ← if k + 1 < is.length then mkAppM ``Prod.fst #[rest] else pure rest
            a := a.set! is[k]! v
            if k + 1 < is.length then rest ← mkAppM ``Prod.snd #[rest]
          mkLambdaFVars #[p] (mkAppN (.const key.inductiveName lvls) a)
        synthOpaque (← enumAny ty p)
      | _, _ => return false
  catch _ => return false

/-- Whether `key` has a total instance at any arguments, which are left opaque. -/
def hasTotalInstance (key : SpecKey) : MetaM Bool := hasTotalInstanceAt key []

/-- Whether relation `n` has a parameter that is a type. -/
def hasTypeParams (n : Name) : MetaM Bool := do
  let info ← getConstInfo n
  forallTelescopeReducing info.type fun xs _ => xs.anyM fun x => return (← inferType x).isSort

/-- A mode's inputs that are type parameters (not parts of a value), for the size-change analysis. -/
def typeArgNames (sched : InductiveSchedule) : MetaM (List Name) := do
  let some (.inductInfo ii) := (← getEnv).find? sched.key.inductiveName | return []
  forallTelescopeReducing ii.type fun xs _ => do
    let mut out := []
    for h : i in [:xs.size] do
      if (← inferType xs[i]).isSort then
        if let some n := sched.argNames[i]? then out := out ++ [n]
    return out

/-- `isFiniteType`'s answers, by type: a fact of the type's declaration, so never stale. -/
initialize finiteTypeCache : IO.Ref (Std.HashMap Name Bool) ← IO.mkRef {}

/-- Whether the type `n` (applied to nothing) is finite: `Bool`, or a non-recursive inductive with no
    parameters or indices whose constructors' fields all have finite types (`BoolType`, `ExtType`). Its
    values are then listed (`AllValues`), and a value drawn from it is a finite search. -/
partial def isFiniteType (n : Name) (visiting : List Name := []) : MetaM Bool := do
  if n == ``Bool then return true
  if let some b := (← finiteTypeCache.get)[n]? then return b
  if visiting.contains n then return false
  let r ← do
    let some (.inductInfo ii) := (← getEnv).find? n | pure false
    if ii.numParams != 0 || ii.numIndices != 0 || ii.isRec || !ii.levelParams.isEmpty then pure false else
    ii.ctors.allM fun c => do
      let ci ← getConstInfoCtor c
      forallTelescopeReducing ci.type fun xs _ => xs.allM fun x => do
        let ty ← whnf (← inferType x)
        match ty with
        | .const m [] => isFiniteType m (n :: visiting)
        | _ => pure false
  finiteTypeCache.modify (·.insert n r)
  return r

/-- Finiteness's value: whether a mode's searches are finite. -/
structure SearchFinite where
  finite : Bool
  deriving BEq, Repr, Inhabited

deriving instance TypeName for SearchFinite

/-- Whether a step searches `key`, at its arguments `args`, finitely: the mode finite, or a total
    instance at the step's types. A polymorphic relation's total can need classes of its type
    arguments (`DecidableEq α`), which the mode's own lookup, at any types, cannot find. -/
def siteFinite (dep : SpecKey → MetaM SearchFinite) (key : SpecKey) (args : List ConstructorExpr) :
    MetaM Bool := do
  if (← dep key).finite then return true
  if (← IO.getEnv "SPECIMEN_KEYLEVEL_TOTALS").isSome then return false
  unless ← hasTypeParams key.inductiveName do return false
  let key := if key.deriveSort == .Generator then { key with deriveSort := .Enumerator } else key
  hasTotalInstanceAt key args

/-- **Finiteness**: whether a checker's or enumerator's chosen schedules search only finitely —
    every constructor draws nothing unconstrained, uses only finite modes, and the mode's recursion
    on itself terminates by size change. A greatest fixpoint: a cycle is finite unless something
    makes it not (whether the cycle's own recursion terminates is the block's size-change question,
    `DeriveTotal`'s). A check of a proposition that is not a relation, and a mode with an instance
    of its own, are finite as their instances are: a check always, a search if it is total. -/
def finiteness : ModeProperty SearchFinite where
  name := `finite
  unknown := ⟨true⟩
  -- (a mode with an instance of its own, hand-written or from an earlier module: total iff it has a
  -- total instance, `Decidable` for a checker, `TotalFor` for a producer (a generator's mode as its
  -- enumerator's: the same program). An earlier module made one exactly where it found the mode finite;
  -- a hand-written instance is taken as it is)
  -- (a check of a proposition that is not a relation, `k ≤ k'`: its `Decidable` at the site, which
  -- the total program's `if` takes and Lean finds when it elaborates it)
  given k := do
    if k.deriveSort == .Checker && !(← isInductive k.inductiveName) then return ⟨true⟩
    let k := if k.deriveSort == .Generator then { k with deriveSort := .Enumerator } else k
    return ⟨← hasTotalInstance k⟩
  failed := ⟨false⟩
  step dep st := match st with
    -- a value drawn from a finite type: all of them searched
    | .Unconstrained _ (.NonRec (n, [])) _ => return ⟨← isFiniteType n⟩
    | .Unconstrained .. => pure ⟨false⟩
    -- (what `DeriveTotal` cannot make total, as it has it (`unsupported`): a value chosen inside an
    -- argument, not as the argument itself; a negated recursive check)
    | .SuchThat vs (.NonRec (_, args)) _ => do
      if !(vs.all fun (v, _) => args.any fun | .Unknown u => u == v | _ => false) then return ⟨false⟩
      return ⟨← (ModeProperty.stepDeps st).allM fun k => siteFinite dep k args⟩
    | .Check (.NonRec (_, args)) _ =>
      return ⟨← (ModeProperty.stepDeps st).allM fun k => siteFinite dep k args⟩
    | .Check (.Rec ..) false | .Check (.MutRec ..) false => pure ⟨false⟩
    | _ => pure ⟨true⟩
  sched vs := ⟨vs.all (·.finite)⟩
  ctors vs := ⟨vs.all (·.finite)⟩
  mode s v := do
    if !v.finite then return v
    -- (a constructor with no schedule, a rule the derivation dropped: the mode is incomplete, not
    -- finite, as `DeriveTotal` has it; else a mode that produces nothing would read as finite)
    if let some (.inductInfo iv) := (← getEnv).find? s.key.inductiveName then
      let scheduled := (s.baseSchedules ++ s.recSchedules).map (·.1)
      unless iv.ctors.all scheduled.contains do return ⟨false⟩
    return ⟨Specimen.SizeChange.selfTerminates (← getEnv) s (← typeArgNames s)⟩
  guidesSearch := true

end Specimen
