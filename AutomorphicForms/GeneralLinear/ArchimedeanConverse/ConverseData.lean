import AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteFunctionalEquation
import AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedTwist
import AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckePolynomials
import AutomorphicForms.GeneralLinear.SatakeSystems.SatakeHeights
import AutomorphicForms.GeneralLinear.ArchimedeanConverse.Gluing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

section
variable [IsTotallyReal k] [AdeleTopologyProperties k]
def HasLocalGodementJacquetData (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (S : Finset (Pl k)) (a : Sys k) (β : (k →+* ℂ) → List CharacterEntry) (Φ : G k n → ℂ) : Prop := AA 1 S a Φ ∧ ∀ τ, GG volume (jA A τ) (β τ) Φ
end

end GeneralLinearForms.ArchimedeanConverse
