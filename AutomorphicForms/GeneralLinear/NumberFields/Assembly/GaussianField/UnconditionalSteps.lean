import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart02
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldSteps
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Parts.Glue
import GaussianModel.SteinbergForms.TrueCovers.Statement.Exponents

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate InnerProductSpace

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Steinberg
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry rA)

section
variable {M : Type} [Monoid M] (σ : M → M)
def nrm (y : M) : ℕ → M
  | 0 => 1
  | r + 1 => y * σ (nrm y r)
end
def Cyc {R : Type} [CommRing R] (σ : R →+* R) (m r : ℕ) : Prop := 0 < r ∧ σ ^ r = 1 ∧ ∃ (J : ℕ) (θ : R),
  {I : Ideal R | I.IsMaximal}.encard ≤ J ∧ IsUnit ((J * m * r).factorial : R) ∧ ∀ j, 0 < j → j < r → IsUnit (θ - (σ ^ j) θ)
def MatrixHilbertNinety : Prop := ∀ (R : Type) [CommRing R] (σ : R →+* R) (m r : ℕ) (s : Matrix (Fin m) (Fin m) R), Cyc σ m r → nrm σ.mapMatrix s r = 1 →
  ∃ y ∈ Submodule.span R (Set.range (nrm σ.mapMatrix s)), IsUnit y ∧ s * σ.mapMatrix y = y
def St_units : Prop := ∀ (R : Type) [CommRing R] [Finite R] (σ : R →+* R) (m r : ℕ) (γ : Matrix (Fin m) (Fin m) R), Cyc σ m r → IsUnit γ →
  σ.mapMatrix γ = γ → ∃ p ∈ Algebra.adjoin R {γ}, nrm σ.mapMatrix p r = γ
def St_root : Prop := ∀ (A : Type) [NormedRing A] (r : ℕ), IsUnit (r : A) → ∃ U ∈ 𝓝 (1 : A), ∀ t ∈ U, ∀ t' ∈ U, ∀ g, t ^ r * g = g * t' ^ r → t * g = g * t'
section
variable {k : Type} [Field k] [NumberField k] (K : Type) [Field K] [NumberField K] [Algebra k K]
def Splits (v : Pl k) : Prop := ∀ w : Pl K, w.under (𝓞 k) = v → w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 k) = 1
def Eta (u : Pl k) : Prop := ∃ η : (Ad k)ˣ →* ℂ, IsChar η ∧ IsUnramifiedWithValueAt η u 1 ∧ ∀ᶠ v in cofinite, ∃ e, IsUnramifiedWithValueAt η v e ∧
  ∑ i ∈ Finset.range (Module.finrank k K), e ^ i = if Splits K v then (Module.finrank k K : ℂ) else 0
end
def sysOf {k : Type} [Field k] [NumberField k] {m : ℕ} (α : Pl k → Fin m → ℂ) : Sys k := fun v => Finset.univ.val.map (α v)
def AutomorphyOverRat : Prop := ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  ∀ γ : Sys ℚ, LanglandsGroupTheory.Represents Θ γ → IsWeaklyAutomorphic γ
end GeneralLinearForms.NoTransfers
