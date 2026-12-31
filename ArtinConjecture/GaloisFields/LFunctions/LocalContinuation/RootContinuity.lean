import ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.Existence
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalFactorLogarithmicSeries
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

theorem th_pos (R : ℕ) : 0 < th R := by unfold th; positivity
theorem th_le (R : ℕ) : th R ≤ 1 := by
  unfold th; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (R : ℝ)]

theorem sr_le (b : Bool) (x : ℝ) : sr b * x ≤ |x| := by
  cases b <;> simp [sr] <;> [exact neg_le_abs x; exact le_abs_self x]

theorem z_strip (Q : ℕ) (hQ : 1 < Q) {m : ℕ} (t : Fin m → ℝ) (u : ℂ) (x : ℂ × Bool × Fin m) (ϑ : ℝ)
    (hϑ : 0 < ϑ) (hb : ‖x.1‖ ≤ (Q : ℝ) ^ ((1 : ℝ) / 2 - ϑ)) (hu : |u.re| < ϑ / 8) : ‖zA Q t u x‖ < 1 := by
  refine (norm_zA_le_exp Q hQ t u x ϑ hb).trans_lt ?_
  rw [Real.exp_lt_one_iff]
  have hL : 0 < Real.log Q := Real.log_pos (by exact_mod_cast hQ)
  have := sr_le x.2.1 u.re
  have : sr x.2.1 * u.re - ϑ < 0 := by linarith
  nlinarith

theorem norm_boolSign_mul (b : Bool) (z : ℂ) : ‖sg b * z‖ = ‖z‖ := by cases b <;> simp [sg]

theorem continuous_rootCoefficient (Q : ℕ) {m : ℕ} (x : ℂ × Bool × Fin m) : Continuous fun t : Fin m → ℝ => zc Q t x := by
  unfold zc
  exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
    ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)))

end ArtinGaloisProofs.LocalFactorLogarithmicSeries
