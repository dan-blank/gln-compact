import AutomorphicForms.GeneralLinear.ArchimedeanConverse.UnramifiedAdditiveCharacter
import AutomorphicForms.GeneralLinear.ArchimedeanConverse.FactorisableVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

def GaugeUnderDiagonalSigns : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (A : G k m → ℂ) (s : Fin m → (Ad k)ˣ) (c₀ : ℂ), (∀ i, s i = 1 ∨ s i = -1) → IsGaugeDominated A → IsGaugeDominated fun h => c₀ * A (dg s * h)
end GeneralLinearForms.ArchimedeanConverse
