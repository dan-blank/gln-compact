import AbelianVarieties.MumfordTate.TateForms.AutomorphicForms.ModularLambda.SeriesTails

open Matrix Topology Filter Complex
open UpperHalfPlane hiding I
open PowerSeries hiding exp sin cos
open scoped MatrixGroups Real
noncomputable section
namespace MumfordTateTateForms.Q.Le
open MumfordTateTateForms.V (UniversalCover₂)
variable {K : IntermediateField ℚ ℂ} {n : ℕ}

theorem log_div_pi_mul_I_im_pos_and_exp {t : ℂ} (t0 : t ≠ 0) (ht : ‖t‖ < 1) :
    0 < (log t / (π * I)).im ∧ exp (π * I * (log t / (π * I)) / ((1 : ℕ) : ℂ)) = t := by
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  refine ⟨?_, ?_⟩
  · rw [im_div_pi_mul_I, Complex.log_re]
    exact div_pos (by linarith [Real.log_neg (norm_pos_iff.2 t0) ht]) Real.pi_pos
  · have e : π * I * (log t / (π * I)) = log t := by field_simp
    rw [Nat.cast_one, div_one, e, Complex.exp_log t0]

end MumfordTateTateForms.Q.Le
