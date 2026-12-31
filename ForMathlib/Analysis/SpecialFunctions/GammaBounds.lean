import ForMathlib.Analysis.Complex.ExpLowerBound
import ForMathlib.Analysis.Complex.VerticalStrips

noncomputable section
namespace AnalyticNumberTheory
open Complex MeasureTheory
open scoped Classical ComplexConjugate Real

theorem inv_Gammaℝ_eq_mul_inv_Gammaℝ_add_two (s : ℂ) : (Gammaℝ s)⁻¹ = s * ((Gammaℝ (s + 2))⁻¹ / (2 * π)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Gammaℝ_def]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Gammaℝ_add_two hs]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

end AnalyticNumberTheory
