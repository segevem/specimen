/-!
# Total searches

`EnumAny α P` is an exact search of the values satisfying `P`: `any k` says whether one of them is
accepted by `k`. Derived for enumerators that have a total worker (`specimen.emitTotal`), it is what
their callers, and the checkers that search with them, use; unlike a size-bounded enumeration, its
`false` means no value satisfying `P` is accepted.
-/

namespace Specimen

universe u

class EnumAny (α : Type u) (P : α → Prop) where
  any : (α → Bool) → Bool
  any_iff : ∀ k, any k = true ↔ ∃ x, P x ∧ k x = true

/-- Whether some value satisfies `P`. -/
instance {α : Type u} {P : α → Prop} [EnumAny α P] : Decidable (∃ x, P x) :=
  decidable_of_iff (EnumAny.any (P := P) (fun _ => true)) (by simp [EnumAny.any_iff])

/-- A witness found: the search accepts. -/
theorem EnumAny.any_of {α : Type u} {P : α → Prop} [EnumAny α P] {k : α → Bool} (x : α) (hx : P x)
    (h : k x = true) : EnumAny.any (P := P) k = true :=
  (EnumAny.any_iff k).mpr ⟨x, hx, h⟩

/-- A search whose continuation is told why its value satisfies `P`: each value found decided again.
    For a recursive call on the value, which terminates by what `P` says of its size. -/
def EnumAny.anyD {α : Type u} {P : α → Prop} [EnumAny α P] [DecidablePred P]
    (k : (x : α) → P x → Bool) : Bool :=
  EnumAny.any (P := P) fun x => if h : P x then k x h else false

theorem EnumAny.anyD_iff {α : Type u} {P : α → Prop} [EnumAny α P] [DecidablePred P]
    (k : (x : α) → P x → Bool) : EnumAny.anyD k = true ↔ ∃ x, ∃ h : P x, k x h = true := by
  unfold EnumAny.anyD
  rw [EnumAny.any_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [dif_pos hx] at h
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, by rw [dif_pos hx]; exact h⟩

/-- Every value of a finite type, listed. -/
class AllValues (α : Type u) where
  all : List α
  complete : ∀ x, x ∈ all

/-- A value of a finite type, drawn: all of them searched. -/
instance {α : Type u} [AllValues α] : EnumAny α (fun _ => True) where
  any k := AllValues.all.any k
  any_iff k := by
    simp only [List.any_eq_true, true_and]
    exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, AllValues.complete x, h⟩⟩

instance : AllValues Bool := ⟨[false, true], fun b => by cases b <;> simp⟩

/-- An equation's one solution: `x = e` searched for `x`. -/
instance {α : Type u} (e : α) : EnumAny α (fun x => x = e) where
  any k := k e
  any_iff k := ⟨fun h => ⟨e, rfl, h⟩, fun ⟨_, hx, h⟩ => hx ▸ h⟩

/-- `e = x` searched for `x`. -/
instance {α : Type u} (e : α) : EnumAny α (fun x => e = x) where
  any k := k e
  any_iff k := ⟨fun h => ⟨e, rfl, h⟩, fun ⟨_, hx, h⟩ => hx ▸ h⟩

end Specimen
