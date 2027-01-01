import AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedTwist
import AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness
import AutomorphicForms.GeneralLinear.WhittakerExponentBound.InducedParameters
import AutomorphicForms.GeneralLinear.GodementJacquet.RankinSelbergConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound

def RankOneArchimedeanLists : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜) (χ : Form k) (x : ι → CharacterEntry), IsSelfDualMeasure μ → χ.n = 1 →
  (∀ i (t : GL (Fin χ.n) 𝕜) g, χ.φ (g * jA A i t) = ch (x i) (dt t) * χ.φ g) → IsArchimedeanParameterList μ A χ fun i => [x i]
def TwistedFormSatakeParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] (f χ : Form k), χ.n = 1 → ∃ g : Form k, g.n = f.n ∧ ∀ v a e, Sat v f.φ a → Sat v χ.φ {e} → Sat v g.φ (a.map (· * e))
def RealInfinitesimalCharacterUnique : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (μ : Measure ℝ) (f : Form F) (L : (F →+* ℂ) → List CharacterEntry) (τ : F →+* ℂ) (l : Multiset ℂ), IsSelfDualMeasure μ →
  (∀ (n : ℕ) (τ : F →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (jA A τ : GL (Fin n) ℝ →* G F n) = infinitePlaceEmbedding _ e) → Eigen f → IsArchimedeanParameterList μ A f L → HasInfinitesimalCharacter τ f.φ l → l = (L τ : Multiset CharacterEntry).map Prod.snd
end GeneralLinearForms.ArchimedeanParameters
