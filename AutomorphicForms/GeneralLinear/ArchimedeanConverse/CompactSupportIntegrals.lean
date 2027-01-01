import AutomorphicForms.GeneralLinear.ArchimedeanConverse.ReducedGammaFactors
import AutomorphicForms.GeneralLinear.ArchimedeanModels.SymmetricBumpOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

def ZetaIntegralsNonvanishingTestFunction : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (w : GL (Fin n) 𝕜 → ℂ) (s : ℂ), μ.IsAddHaarMeasure → Continuous w → w ≠ 0 →
  (∃ Ψ : 𝓢(Mx n 𝕜, ℂ), Cpt Ψ ∧ GodementJacquetIntegralLeft μ (MonoidHom.id _) w Ψ (0, s) 1 ≠ 0) ∧ ∃ Ψ : 𝓢(Mx n 𝕜, ℂ), Cpt Ψ ∧ GodementJacquetIntegralRight μ (MonoidHom.id _) w Ψ (0, s) 1 ≠ 0

end GeneralLinearForms.ArchimedeanConverse
