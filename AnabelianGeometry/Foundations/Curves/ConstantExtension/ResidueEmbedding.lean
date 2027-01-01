import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

section gen
variable {KK F : Type} [Field KK] [Field F] [Algebra KK F]

theorem not_valuation_lt_one_of_inv_mem (V : ValuationSubring F) {x : F} (h0 : x ≠ 0) (h1 : x⁻¹ ∈ V) :
    ¬ V.valuation x < 1 := by
  intro hd
  have hinv : V.valuation x⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 h1
  have : (1 : V.ValueGroup) < 1 := calc
    (1 : _) = V.valuation (x * x⁻¹) := by rw [mul_inv_cancel₀ h0, map_one]
    _ = V.valuation x * V.valuation x⁻¹ := map_mul _ _ _
    _ ≤ V.valuation x := mul_le_of_le_one_right' hinv
    _ < 1 := hd
  exact lt_irrefl _ this

theorem eq_of_valuation_algebraMap_sub_lt_one (V : HPlace KK F) {a : F} {c c' : KK}
    (h : V.1.valuation (algebraMap KK F c - a) < 1)
    (h' : V.1.valuation (algebraMap KK F c' - a) < 1) : c = c' := by
  by_contra hne
  have hd : V.1.valuation (algebraMap KK F (c - c')) < 1 := by
    have : algebraMap KK F (c - c') = (algebraMap KK F c - a) - (algebraMap KK F c' - a) := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  have h0 : algebraMap KK F (c - c') ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap KK F).injective, sub_eq_zero]; exact hne
  exact not_valuation_lt_one_of_inv_mem V.1 h0 (by rw [← map_inv₀]; exact V.2.1 _) hd

end gen

end UltralimitFunctionField
end G
end PadicSections
