import SpecimenTest.Correctness.Suite.Prelude

/-! # A checker's `false` is a refutation

A derived checker answers `.ok false` only when its relation is false. A search for a witness that
finds none among the values it can reach within its budget is inconclusive, not a refutation: a
larger value may still be one. -/

open Basalt Specimen.Correctness

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true

namespace CheckerRefuteTest

/-- `m` is a square; its root ranges over all of `Nat`, unconstrained by any relation. -/
inductive IsSquare : Nat → Prop where
  | mk : ∀ m n, n * n = m → IsSquare m

derive_mutual checker (fun m => IsSquare m)

def verdict (r : Except Plausible.GenError Bool) : String :=
  match r with
  | .ok true => "true"
  | .ok false => "false"
  | .error _ => "inconclusive"

-- `1764 = 42 * 42`: the search reaches the root once the budget does.
#guard verdict (DecOpt.decOpt (IsSquare 1764) 50) == "true"
-- Below that the root is out of reach: inconclusive, not `false`.
#guard verdict (DecOpt.decOpt (IsSquare 1764) 5) == "inconclusive"
-- No root exists, but a bounded search over `Nat` cannot show it.
#guard verdict (DecOpt.decOpt (IsSquare 1763) 50) == "inconclusive"

end CheckerRefuteTest
