import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PolynomialValuationAtValue

open Polynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem val_const (W : ValuationSubring E) (hk : ∀ c : k, algebraMap k E c ∈ W) (c : k) (hc : c ≠ 0) :
    W.valuation (algebraMap k E c) = 1 := by
  have h1 := (W.valuation_le_one_iff _).2 (hk c)
  have h2 := (W.valuation_le_one_iff _).2 (hk c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : W.valuation (algebraMap k E c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap k E).injective]; exact hc
  rw [inv_le_one₀ (zero_lt_iff.2 h0)] at h2
  exact le_antisymm h1 h2

end PolynomialValuationAtValue
end G
end PadicSections
