import AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms
import AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.ComplexAnalysis.FiniteOrderLemmas

open Complex Polynomial GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorReduction
open GeneralLinearForms.Proofs₂.FiniteOrderEntire

theorem finiteOrder_add (E E' : ℂ → ℂ) (h : IsEntireFiniteOrderInStrips E) (h' : IsEntireFiniteOrderInStrips E') : IsEntireFiniteOrderInStrips fun s => E s + E' s := by
  refine ⟨h.1.add h'.1, fun A => ?_⟩
  obtain ⟨C, ρ, hC⟩ := h.2 A
  obtain ⟨C', ρ', hC'⟩ := h'.2 A
  refine ⟨|C| + |C'|, max ρ ρ', fun s hs => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
  have e1 : Real.exp ((1 + ‖s‖) ^ ρ) ≤ Real.exp ((1 + ‖s‖) ^ max ρ ρ') :=
    Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _))
  have e2 : Real.exp ((1 + ‖s‖) ^ ρ') ≤ Real.exp ((1 + ‖s‖) ^ max ρ ρ') :=
    Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le h1 (le_max_right _ _))
  calc ‖E s + E' s‖ ≤ ‖E s‖ + ‖E' s‖ := norm_add_le _ _
    _ ≤ C * Real.exp ((1 + ‖s‖) ^ ρ) + C' * Real.exp ((1 + ‖s‖) ^ ρ') := add_le_add (hC s hs) (hC' s hs)
    _ ≤ |C| * Real.exp ((1 + ‖s‖) ^ ρ) + |C'| * Real.exp ((1 + ‖s‖) ^ ρ') :=
      add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    _ ≤ |C| * Real.exp ((1 + ‖s‖) ^ max ρ ρ') + |C'| * Real.exp ((1 + ‖s‖) ^ max ρ ρ') :=
      add_le_add (mul_le_mul_of_nonneg_left e1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left e2 (abs_nonneg _))
    _ = _ := by ring

theorem finiteOrder_fun_mul (E E' : ℂ → ℂ) (h : IsEntireFiniteOrderInStrips E) (h' : IsEntireFiniteOrderInStrips E') : IsEntireFiniteOrderInStrips fun s => E s * E' s := finiteOrder_mul E E' h h'

theorem finiteOrder_inv_GammaR (h : DirichletAnalysis.GammaRealInverseBound) : IsEntireFiniteOrderInStrips fun s => (Gammaℝ s)⁻¹ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨differentiable_Gammaℝ_inv, fun _ => ⟨Real.exp (|C| * |C| ^ (2 : ℝ)), 2 + 1, fun s _ => ?_⟩⟩
  rw [← Real.exp_add]
  refine (hC s).trans (Real.exp_le_exp.2 ?_)
  have hx : (0 : ℝ) < 1 + ‖s‖ := by linarith [norm_nonneg s]
  have := aux |C| 2 (1 + ‖s‖) (abs_nonneg _) (by norm_num) hx
  rw [Real.rpow_two] at this
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg (1 + ‖s‖))]

theorem ginv (z : ℂ) : (Gammaℝ z)⁻¹ = z / (2 * Real.pi) * (Gammaℝ (z + 2))⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, Gammaℝ_def, Gamma_zero]
  rw [Gammaℝ_add_two hz]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hG : Gammaℝ z = 0
  · simp [hG]
  field_simp

end GeneralLinearForms.Proofs₂.GammaFactorReduction
