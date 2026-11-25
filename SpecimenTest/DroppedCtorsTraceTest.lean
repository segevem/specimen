import Specimen

/-!
# A mode that loses a constructor is not derived

`AllBelow.step` has a `∀` premise no schedule can discharge. The checker would lack that rule, which is
invisible in the emitted code: the mode fails instead, and asking for it is an error that names the
constructor and why. `trace.specimen.droppedCtors` reports each drop as it happens.
-/

inductive AllBelow : Nat → Prop where
  | zero : AllBelow 0
  | step : ∀ n, (∀ m, m < n → AllBelow m) → AllBelow n

set_option trace.specimen.droppedCtors true in
/-- trace: [specimen.droppedCtors] dropped AllBelow.step from AllBelow[] as Schedules.DeriveSort.Checker -/
#guard_msgs (trace, drop info, drop warning, drop error, substring := true) in
derive_mutual checker (fun n => AllBelow n)

/-- error: No schedule found for AllBelow[] Schedules.DeriveSort.Checker: Failed to derive schedules for AllBelow: AllBelow[] has no schedule for AllBelow.step -/
#guard_msgs (error, drop info, drop warning, substring := true) in
derive_mutual checker (fun n => AllBelow n)
