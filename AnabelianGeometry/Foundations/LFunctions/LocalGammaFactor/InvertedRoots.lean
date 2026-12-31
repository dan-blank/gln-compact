import AnabelianGeometry.Foundations.LFunctions.CharacterTwists.CommonSeries
import AnabelianGeometry.Foundations.AutomorphicForms.HoweVectors.Part04
import AnabelianGeometry.Foundations.LFunctions.CharacterTwists.Part02
import AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CoefficientFunctionalEquation
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.FunctionalEquationPowerSeries
open Cv Cv.GodementJacquetCoefficient B2 ConverseTheoremTwists
variable {Om : Type} [Field Om]
def IsReciprocalRootPolynomial (p p' : Om[X]) : Prop := p'.eval 0 = 1 ∧ ∃ (c : Om) (n : ℕ), c ≠ 0 ∧ ∀ T, T ≠ 0 → p.eval T⁻¹ * T ^ n = c * p'.eval T
theorem IsReciprocalRootPolynomial.mul {p p' q q' : Om[X]} (h : IsReciprocalRootPolynomial p p') (h' : IsReciprocalRootPolynomial q q') : IsReciprocalRootPolynomial (p * q) (p' * q') := by
  obtain ⟨a, c, n, b, h⟩ := h
  obtain ⟨a', c', n', b', h'⟩ := h'
  exact ⟨by simp [a, a'], c * c', n + n', mul_ne_zero b b', fun T t => by rw [eval_mul, eval_mul, pow_add, mul_mul_mul_comm, h T t, h' T t, mul_mul_mul_comm]⟩
theorem IsReciprocalRootPolynomial.ne {p p' : Om[X]} (h : IsReciprocalRootPolynomial p p') : (p' : PowerSeries Om) ≠ 0 := fun e => by simpa [coe_eq_zero_iff.1 e] using h.1
end PadicSections.G.FunctionFieldLanglands.FunctionalEquationPowerSeries
