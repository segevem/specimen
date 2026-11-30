import Lean

/-!
# A certificate for a rule a floor leaves out

`W.floor` (`specimen.deriveFloors`) may leave out a rule with a call on an input not smaller than
its own (an elimination rule, say), when the floor is in any case at most what that rule costs:
`floor_cert W.floor` proves `W.floor ins ≤ c + W.floor args₁ + …` by unfolding the floor at each of
its applications on a constructor term (its matches then decided), and `omega` over the minima.
-/

open Lean Meta Elab Tactic

/-- `W.floor ins ≤ rhs`, each application of the floor at a constructor term unfolded. -/
elab "floor_cert " f:ident : tactic => withMainContext do
  let fn ← realizeGlobalConstNoOverloadWithInfo f
  let eqDef := mkIdent (fn ++ `eq_def)
  for _ in [:64] do
    let tgt ← instantiateMVars (← getMainTarget)
    let env ← getEnv
    let found := tgt.find? fun e =>
      e.isAppOf fn && e.getAppArgs.any fun a =>
        match a.getAppFn.constName? with
        | some c => env.isConstructor c
        | none => false
    let some app := found | break
    let args ← app.getAppArgs.mapM fun a => Term.exprToSyntax a
    evalTactic (← `(tactic| rw [$eqDef:ident $args*]))
    -- (named, not quoted: `minFloor` is Basalt's, not imported here)
    let mf := mkIdent (Name.mkStr3 "Specimen" "SizeSplit" "minFloor")
    let mfa := mkIdent (Name.mkStr4 "Specimen" "SizeSplit" "minFloor" "minFloorAux")
    evalTactic (← `(tactic| try simp only [$mf:ident, $mfa:ident]))
  evalTactic (← `(tactic| ((try simp only [Nat.min_def]); repeat (first | omega | split))))
