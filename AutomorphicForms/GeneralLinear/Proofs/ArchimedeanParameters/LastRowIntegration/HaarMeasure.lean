import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.MatrixFubini

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem zero_le_modulus (x : 𝕜) : 0 ≤ md x := by unfold md; positivity

def Q (y : Fin (m + 1) → 𝕜) (Z : Fin m → Fin (m + 1) → 𝕜) : Mx (m + 1) 𝕜 := AppendLastRow y (of.symm (of Z * of (lastRowMatrix₃ y)))

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

variable (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

def LastRowIteratedIntegral (H : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ y, ∫⁻ x, ∫⁻ b, H (gm (Q y (AppendLastColumn₂ x b))) *
  ENNReal.ofReal ((md (y (Fin.last m)))⁻¹ * (md (of x).det)⁻¹ ^ (m + 1)) ∂(Measure.pi fun _ => μ) ∂muM μ m m ∂(Measure.pi fun _ => μ)

end GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
