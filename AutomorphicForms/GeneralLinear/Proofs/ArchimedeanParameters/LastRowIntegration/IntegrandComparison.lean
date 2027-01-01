import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.InnerIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem meas_D : Measurable (D : (Fin n → 𝕜) → GL (Fin n) 𝕜) :=
  gm_meas.comp (show Continuous fun t : Fin n → 𝕜 => (of.symm (diagonal t) : Mx n 𝕜) from Continuous.matrix_diagonal continuous_id).measurable
theorem measurable_weight₂ (hc : Continuous (md : 𝕜 → ℝ)) : Measurable (wn n : (Fin n → 𝕜) → ℝ) := by
  show Measurable fun t : Fin n → 𝕜 => ∏ i : Fin n, md (t i) ^ (2 * (i.val : ℝ) - n)
  exact Finset.measurable_prod _ fun i _ => ((hc.measurable.comp (measurable_pi_apply i)).pow_const _)
theorem measurable_md_det (hc : Continuous (md : 𝕜 → ℝ)) : Measurable fun a : GL (Fin n) 𝕜 => md a.val.det :=
  (hc.comp (GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.cont_det.comp GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.emb.continuous)).measurable

def φ1 (p : GL (Fin n) 𝕜 × (Fin n → 𝕜)) : GL (Fin n) 𝕜 := D p.2 * p.1
def w1 (p : GL (Fin n) 𝕜 × (Fin n → 𝕜)) : ℝ≥0 := (wn n p.2).toNNReal
def w2 (p : (Fin (m + 1) → 𝕜) × GL (Fin m) 𝕜 × (Fin m → 𝕜)) : ℝ≥0 :=
  ((md (D p.2.2 * p.2.1).val.det)⁻¹ * wn m p.2.2 * (md (p.1 (Fin.last m)))⁻¹).toNNReal

theorem meas_φ1 : Measurable (φ1 : GL (Fin n) 𝕜 × (Fin n → 𝕜) → _) := (meas_D.comp measurable_snd).mul measurable_fst
theorem meas_w1 (hc : Continuous (md : 𝕜 → ℝ)) : Measurable (w1 : GL (Fin n) 𝕜 × (Fin n → 𝕜) → _) :=
  measurable_real_toNNReal.comp ((measurable_weight₂ hc).comp measurable_snd)
variable (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

theorem ae_ne (k : ℕ) : ∀ᵐ t ∂(Measure.pi fun _ : Fin k => μ), ∀ i, t i ≠ 0 :=
  ae_all_iff.2 fun i => Measure.ae_eval_ne (fun _ => μ) i 0

end GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
