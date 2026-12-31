import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.LeadingCoefficientProduct
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace LaurentCoefficientDivision

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem exact (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {n : ℤ} {f : C.F}
    (hf : V.1.valuation f ≤ V.1.valuation t ^ (-n)) (h0 : C.cf V t n f ≠ 0) :
    V.1.valuation f = V.1.valuation t ^ (-n) := by
  by_contra hne
  have hlt := lt_of_le_of_ne hf hne
  have t0 : V.1.valuation t ≠ 0 := by simpa using Cv.ne_zero_of_isUnif₁₀ V ht
  have h1 : V.1.valuation (f * t ^ n) < 1 := by
    rw [map_mul, map_zpow₀]
    have := mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 (zpow_ne_zero n t0))
    rwa [← zpow_add₀ t0, neg_add_cancel, zpow_zero] at this
  have h2 := ht.2 _ h1
  have h3 : V.1.valuation f ≤ V.1.valuation t ^ (-(n - 1)) := by
    rw [map_mul, map_zpow₀] at h2
    have := mul_le_mul' h2 (le_refl (V.1.valuation t ^ (-n)))
    rwa [mul_assoc, ← zpow_add₀ t0, add_neg_cancel, zpow_zero, mul_one, ← zpow_one_add₀ t0,
      show 1 + -n = -(n - 1) by ring] at this
  exact h0 (((hc V t ht).2.2.1 f (n - 1)).1 h3 n (by omega))

theorem valuation_div_le_and_laurentCoeff_div (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {n₀ n₁ : ℤ} {h₀ h₁ : C.F}
    (h0v : V.1.valuation h₀ ≤ V.1.valuation t ^ (-n₀)) (h0c : C.cf V t n₀ h₀ ≠ 0)
    (h1v : V.1.valuation h₁ ≤ V.1.valuation t ^ (-n₁)) :
    V.1.valuation (h₁ / h₀) ≤ V.1.valuation t ^ (-(n₁ - n₀)) ∧
      C.cf V t (n₁ - n₀) (h₁ / h₀) = C.cf V t n₁ h₁ / C.cf V t n₀ h₀ := by
  have hex := exact hc ht h0v h0c
  have hne : h₀ ≠ 0 := by
    intro hz; apply h0c; rw [hz]; exact LaurentCoefficientShift.laurentCoeff_zero₂ hc ht n₀
  have t0 : V.1.valuation t ≠ 0 := by simpa using Cv.ne_zero_of_isUnif₁₀ V ht
  have hv : V.1.valuation (h₁ / h₀) ≤ V.1.valuation t ^ (-(n₁ - n₀)) := by
    rw [map_div₀, hex, show -(n₁ - n₀) = -n₁ - -n₀ by ring, zpow_sub₀ t0]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' h1v le_rfl
  refine ⟨hv, ?_⟩
  have hm := LeadingCoefficientMul.laurentCoeff_mul hc ht (n₁ - n₀) n₀ (h₁ / h₀) h₀ hv h0v
  rw [div_mul_cancel₀ _ hne, sub_add_cancel] at hm
  rw [hm, mul_div_assoc, div_self h0c, mul_one]

end LaurentCoefficientDivision

end PadicSections.G.Mv
