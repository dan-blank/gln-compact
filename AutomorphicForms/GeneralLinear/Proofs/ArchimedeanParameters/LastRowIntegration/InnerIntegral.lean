import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.UnipotentAverage

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem mp_real (hpos : ∀ x : 𝕜, x ≠ 0 → 0 < md x) {t : 𝕜} (ht : t ≠ 0) (r : ℝ) : mp t (r : ℂ) = ((md t ^ r : ℝ) : ℂ) := by
  rw [mp, Real.rpow_def_of_pos (hpos t ht), Complex.ofReal_exp]; push_cast; ring_nf

theorem D_eq {t : Fin n → 𝕜} (h : ∀ i, t i ≠ 0) : dg (fun i => Units.mk0 _ (h i)) = D t := (gm_eq _ rfl).symm

theorem inner_integrand_eq_weight_smul (hpos : ∀ x : 𝕜, x ≠ 0 → 0 < md x) (F : GL (Fin n) 𝕜 → ℂ) (o : GL (Fin n) 𝕜) {t : Fin n → 𝕜} (h : ∀ i, t i ≠ 0) :
    inI F o t = (wn n t).toNNReal • F (D t * o) := by
  have e : ∏ i : Fin n, mp (t i) (2 * i.val - n) = ((wn n t : ℝ) : ℂ) := by
    rw [wn, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mp_real hpos (h i)]; push_cast; rfl
  rw [inI, dif_pos h, D_eq h, e, NNReal.smul_def, Real.coe_toNNReal _ (wn_nonneg t), Complex.real_smul, mul_comm]
end GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
