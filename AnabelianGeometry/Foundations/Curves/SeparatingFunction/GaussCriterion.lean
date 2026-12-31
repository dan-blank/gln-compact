import Mathlib
import AnabelianGeometry.Foundations.Curves.SeparatingFunction.Lemmas

noncomputable section

namespace PadicSections
namespace G

open Polynomial Finset

namespace GrdNineDGauss

variable {k₁ : Type} [Field k₁]

theorem mul_lt {O : ValuationSubring k₁} {a b : k₁} (ha : a ∈ O) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  calc O.valuation a * O.valuation b ≤ 1 * O.valuation b :=
        mul_le_mul' ((O.valuation_le_one_iff a).2 ha) le_rfl
    _ = O.valuation b := one_mul _
    _ < 1 := hb

end GrdNineDGauss

end G
end PadicSections
