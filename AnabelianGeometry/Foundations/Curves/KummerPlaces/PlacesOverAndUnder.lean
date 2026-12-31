import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.PlacesAbove

namespace PadicSections
namespace G
open B

section Val
variable {F M : Type} [Field F] [Field M] [Algebra F M]

theorem valuation_lt_one_iff_inv_not_mem₅ {K : Type} [Field K] (A : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < A.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  rw [one_lt_inv₀ h0]

theorem valuation_lt_one_iff_algebraMap {V : ValuationSubring F} {W : ValuationSubring M}
    (hW : ∀ a : F, algebraMap F M a ∈ W ↔ a ∈ V) (c : F) :
    V.valuation c < 1 ↔ W.valuation (algebraMap F M c) < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : algebraMap F M c ≠ 0 := (map_ne_zero _).2 hc
  rw [valuation_lt_one_iff_inv_not_mem₅ V hc, valuation_lt_one_iff_inv_not_mem₅ W hc', ← map_inv₀, hW]

theorem valuation_algebraMap_eq_zpow {V : ValuationSubring F} {W : ValuationSubring M}
    (hW : ∀ a : F, algebraMap F M a ∈ W ↔ a ∈ V) {c t : F} (ht : t ≠ 0) {n : ℤ}
    (h : V.valuation c = V.valuation t ^ n) :
    W.valuation (algebraMap F M c) = W.valuation (algebraMap F M t) ^ n := by
  have hvt : V.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  have hwt : W.valuation (algebraMap F M t) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 ht)
  have hx1 : V.valuation (c * t ^ (-n)) = 1 := by
    rw [map_mul, map_zpow₀, h, ← zpow_add₀ hvt, add_neg_cancel, zpow_zero]
  have hc : c ≠ 0 := by
    rintro rfl; simp at hx1
  have hxV : c * t ^ (-n) ∈ V := (ValuationSubring.valuation_le_one_iff _ _).1 hx1.le
  have hxV' : (c * t ^ (-n))⁻¹ ∈ V := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hx1, inv_one]
  have h1 := (hW _).2 hxV
  have h2 := (hW _).2 hxV'
  rw [← ValuationSubring.valuation_le_one_iff] at h1 h2
  rw [map_inv₀, map_inv₀] at h2
  have h3 : W.valuation (algebraMap F M (c * t ^ (-n))) = 1 := by
    refine le_antisymm h1 ?_
    have h0 : 0 < W.valuation (algebraMap F M (c * t ^ (-n))) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff, map_ne_zero]
      exact mul_ne_zero hc (zpow_ne_zero _ ht)
    exact (inv_le_one₀ h0).1 h2
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀] at h3
  calc W.valuation (algebraMap F M c)
      = W.valuation (algebraMap F M c) * W.valuation (algebraMap F M t) ^ (-n) *
          W.valuation (algebraMap F M t) ^ n := by
        rw [mul_assoc, ← zpow_add₀ hwt, neg_add_cancel, zpow_zero, mul_one]
    _ = _ := by rw [h3, one_mul]

end Val

end G
end PadicSections
