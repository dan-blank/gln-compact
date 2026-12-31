import Mathlib
import AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs
import AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem valuation_lt_one_iff_inv_notMem₉ {K : Type} [Field K] (V : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    V.valuation x < 1 ↔ x⁻¹ ∉ V := by
  have h0 : 0 < V.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0, not_le]

theorem valuation_comap_lt_one_iff₁₅ {K L : Type} [Field K] [Field L] (φ : L →+* K) (V : ValuationSubring K)
    (W : ValuationSubring L) (hW : W = V.comap φ) (x : L) :
    W.valuation x < 1 ↔ V.valuation (φ x) < 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  have hφ : φ x ≠ 0 := (map_ne_zero φ).2 hx
  rw [valuation_lt_one_iff_inv_notMem₉ W hx, valuation_lt_one_iff_inv_notMem₉ V hφ, ← map_inv₀, hW, ValuationSubring.mem_comap]

end G
end PadicSections
end
