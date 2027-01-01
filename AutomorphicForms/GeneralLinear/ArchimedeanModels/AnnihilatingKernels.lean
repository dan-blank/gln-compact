import AutomorphicForms.GeneralLinear.ArchimedeanModels.WhittakerModel

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

open Polynomial
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]

def eK (ν : Measure (GL (Fin n) 𝕜)) (j : GL (Fin n) 𝕜 →* H) (ε : GL (Fin n) 𝕜 → ℂ) (h : H → ℂ) (g : H) : ℂ := ∫ o, ε o * h (g * j o) ∂ν
def Rb [MeasurableSpace 𝕜] (μ : Measure 𝕜) (j : GL (Fin n) 𝕜 →* H) (F : GL (Fin n) 𝕜 → ℂ) (h : H → ℂ) (g : H) : ℂ := GeneralLinearIntegral μ fun x => F x * h (g * j x)
def AnnihilatorOfPrincipalSeriesKillsClass : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (c : ℤ) (L : ι → List CharacterEntry) (i : ι) (F : GL (Fin f.n) 𝕜 → ℂ), IsSelfDualMeasure μ → (c = 1 ∨ c = -1) → IsClosedInvariantFormSpace f M 𝒰 → HasPrincipalSeriesWhittakerModel μ A c L 𝒰 → (∀ i, (L i).length = f.n) → IsRapidlyIntegrableKernel μ F →
  (∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (L i), ∀ g, Rb μ (MonoidHom.id _) F φ g = 0) → ∀ v, InCuspidalClass f v → ∀ g, cJ μ A i F v g = 0
end GeneralLinearForms.ArchimedeanModels
