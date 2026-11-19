import Specimen.Correctness.CheckComplete
import Specimen.Correctness.TotalLaws
import Specimen.Correctness.SoundOf

/-!
# A total producer as a sized enumerator and generator

A `TotalFor` serves every caller that asks for an `EnumFor` or a `BacktrackGenFor`: its program, the
sizes unused. At low priority, so that a derived (fuelled) instance is the one found where both exist.
Its laws hold at every size, from `run_holds` at `SGen`: it is complete and sound, and its enumeration
exhaustive, so that a search of it that finds nothing refutes the premise.
-/

namespace Specimen.Correctness

open Specimen

variable {α : Type} {P : α → Prop} [TotalFor α P]

instance (priority := low) instEnumForOfTotal : EnumFor α P := ⟨fun _ _ => TotalFor.run (P := P)⟩

instance (priority := low) instBacktrackGenForOfTotal : BacktrackGenFor α P := ⟨fun _ _ => TotalFor.run (P := P)⟩

/-- The total program at `SGen`, through the generator monad's instances (`Gen`'s), produces exactly
    the values satisfying `P`. -/
theorem produces_run_iff {x : α} :
    Produces (@TotalFor.run α P _ SGen (@instMonadOfGen SGen _) _ _ : SGen α) x ↔ P x := by
  have := TotalFor.run_holds (P := P) (G := SGen) (· = x)
  simp only [LawfulHolds.Holds, exists_eq_right] at this
  exact this

instance : @EnumExhaustive α P instEnumForOfTotal where
  produces _ _ _ hx := produces_run_iff.mpr hx

instance : @BacktrackGenForSound α P instBacktrackGenForOfTotal where
  sound _ _ _ h := produces_run_iff.mp h

instance : @BacktrackGenForComplete α P instBacktrackGenForOfTotal where
  complete _ hx := ⟨0, fun _ _ _ _ => produces_run_iff.mpr hx⟩

/-- The law the soundness proofs of the generators that call the adapter use. -/
@[specimen_sound]
theorem totalFor_gen_sound (s l : Nat) :
    succObs.spec (@BacktrackGenFor.gen α P instBacktrackGenForOfTotal SGen _ _ _ _ _ _ s l) fun x => P x :=
  fun _ h => produces_run_iff.mp h

end Specimen.Correctness
