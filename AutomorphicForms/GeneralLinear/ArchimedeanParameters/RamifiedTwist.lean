import AutomorphicForms.GeneralLinear.ArchimedeanParameters.Statement
import AutomorphicForms.GeneralLinear.Background.ExponentsAdd
import AutomorphicForms.GeneralLinear.HighlyRamifiedCharacters.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def GodementJacquetRamifiedTwist : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), IsSelfDualMeasure μ →
  ∀ (M : ℕ) (T : Finset (Pl k)) (f : Form k) (a : Sys k) (L : ι → List CharacterEntry), DeepCharacters.IsPlacesOverModulus M T → Par f T a → IsArchimedeanParameterList μ A f L → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ χ : DirichletCharacter ℂ (M ^ (2 * j)), DeepCharacters.Dch M j χ →
  ∃ (H H' : ℂ → ℂ) (c b : ℂ), Differentiable ℂ H ∧ Differentiable ℂ H' ∧ c ≠ 0 ∧
    IsEuler T (fun v => eulerFactorPolynomial ((a v).map (· * DeepCharacters.dc χ v))) H ∧ IsEuler T (fun v => eulerFactorPolynomial ((a v).map fun z => (z * DeepCharacters.dc χ v)⁻¹)) H' ∧
    ∀ s, H s * ∏ i, GaussianGammaProductRight 𝕜 (L i) s = c * exp (b * s) * H' (1 - s) * ∏ i, GaussianGammaProductLeft 𝕜 (L i) s
end GeneralLinearForms.ArchimedeanParameters
