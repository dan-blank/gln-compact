import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Defs
import AnabelianGeometry.Foundations.Valuations.PlacesAbove.Statement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem valuation_eq_one_of_pow_eq_self₅ {M : Type} [Field M] (w : ValuationSubring M) (a : M) (N : ℕ)
    (hN : 2 ≤ N) (ha : a ^ N = a) (h0 : a ≠ 0) : w.valuation a = 1 := by
  have h1 := mem_of_pow_eq_self_of_two_le w a N hN ha
  have h2 : a⁻¹ ∈ w := mem_of_pow_eq_self_of_two_le w a⁻¹ N hN (by rw [inv_pow, ha])
  apply le_antisymm ((w.valuation_le_one_iff _).2 h1)
  have h3 := (w.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at h3
  have h4 : w.valuation a ≠ 0 := by simpa using h0
  exact (inv_le_one₀ (pos_iff_ne_zero.2 h4)).1 h3

end KummerReductionSourceData
end G
end PadicSections
