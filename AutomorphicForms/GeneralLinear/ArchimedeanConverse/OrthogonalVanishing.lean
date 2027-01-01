import AutomorphicForms.GeneralLinear.ArchimedeanModels.Statement
import AutomorphicForms.GeneralLinear.ArchimedeanParameters.Statement
import AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SphericalHeckeOperators
import AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import AutomorphicForms.GeneralLinear.LocalZetaFunction.RationalFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def Ety (X : Subgroup (G k m)) (χ : G k m → ℂ) (F : G k m → ℂ) : Prop := ∀ x ∈ X, ∀ g, F (g * x) = χ x * F g
def IsUniformlyContinuousFormOfType (f : Form k) (M : (Ad k)ˣ) (X : Subgroup (G k f.n)) (χ : G k f.n → ℂ) (v : AdelicBoundedContinuous k f.n) : Prop :=
  (v = 0 ∨ InCuspidalClass f v) ∧ Lev Set.univ M v ∧ Continuous (fun x : GL (Fin f.n) (EE k) => RightTranslationOperator₂ (jE x) v) ∧ Ety X (fun x => (χ x)⁻¹) v
def WhittakerFactorisation₂ [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (L : (k →+* ℂ) → List CharacterEntry) (v : G k m → ℂ) (κ : G k m → ℂ) (F : (k →+* ℂ) → GL (Fin m) ℝ → ℂ) : Prop :=
  (∀ τ, F τ ∈ NormalisedPrincipalSeries (L τ)) ∧ WhittakerFactorsAtInfinity A (-1) v κ fun τ => Wf volume (-1) (L τ) (F τ)
def MdK [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (L : (k →+* ℂ) → List CharacterEntry) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k m)) (κ : G k m → ℂ) : Prop :=
  ∀ F : (k →+* ℂ) → GL (Fin m) ℝ → ℂ, (∀ τ, F τ ∈ NormalisedPrincipalSeries (L τ)) → ∃ v ∈ 𝒰, IsSmoothVector₃ v ∧ IsSmoothAtInfinity₄ A v ∧ WhittakerFactorisation₂ A L v κ F

def SphericalSatakeParametersAgree : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (u : Pl k) (f : Form k), ∃ β : Multiset ℂ, (0 : ℂ) ∉ β ∧
  ∀ φ, InCuspidalClass f φ → (∀ x ∈ KO u f.n, ∀ g, φ (g * finitePlaceEmbedding u x) = φ g) → Sat u φ β
end GeneralLinearForms.ArchimedeanConverse
