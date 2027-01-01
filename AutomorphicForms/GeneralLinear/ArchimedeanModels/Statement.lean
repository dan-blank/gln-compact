import AutomorphicForms.GeneralLinear.ArchimedeanParameters.Defs
import AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates
import AutomorphicForms.GeneralLinear.Background.TrivialFieldClass

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def ClosedInvariantSpaceEqOfOrthogonal : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) (M : (Ad k)ˣ) (𝒰 𝒰₀ : Submodule ℂ (AdelicBoundedContinuous k f.n)), IsClosedInvariantFormSpace f M 𝒰 → IsClosedInvariantFormSpace f M 𝒰₀ → 𝒰₀ ≤ 𝒰 →
  (∀ v ∈ 𝒰, (∀ u ∈ 𝒰₀, ip (v : G k f.n → ℂ) u = 0) → v = 0) → 𝒰₀ = 𝒰
def PrincipalSeriesModelExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (c : ℤ)
  (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), IsSelfDualMeasure μ → (c = 1 ∨ c = -1) → IsClosedInvariantFormSpace f M 𝒰 → 𝒰 ≠ ⊥ → ∃ L, IsArchimedeanParameterList μ A f L ∧ HasPrincipalSeriesWhittakerModel μ A c L 𝒰
end GeneralLinearForms.ArchimedeanModels
