import Mathlib
import AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.GenericValuesInjective
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.CompositeReduction
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.GenericComponents
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.DivisionPoints
import AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.ImplicitDifferentiation

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Finset

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem value_inv_of_ne_zero (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {f : C.F} (hf : f ∈ V.1) (h0 : C.vl V f ≠ 0) : f⁻¹ ∈ V.1 ∧ C.vl V f⁻¹ = (C.vl V f)⁻¹ := by
  have hf0 : f ≠ 0 := by rintro rfl; apply h0; simpa using value_algebraMap₂ C V 0
  have hs := valuation_sub_value_lt_one_of_uniformizer C hcj hun V hf
  have hv : V.1.valuation f = 1 := by
    have hc := Cv.curve_valuation_algebraMap_eq_one V h0
    have e : V.1.valuation f =
        V.1.valuation ((f - algebraMap Ω C.F (C.vl V f)) + algebraMap Ω C.F (C.vl V f)) := by
      rw [sub_add_cancel]
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hs), hc]
  have hi : f⁻¹ ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_inv₀, hv, inv_one]
  refine ⟨hi, ?_⟩
  have hm := value_mul_of_mem C hcj hun V hf hi
  rw [mul_inv_cancel₀ hf0, Cv.placeValue_one₂] at hm
  exact (eq_inv_of_mul_eq_one_right hm.symm)

end

end PadicSections.G
