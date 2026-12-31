import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open GeneralLinearForms.Local (sm)

abbrev Terms := Nat.Primes → ℕ+ → ℂ
def EulerProductOfTerms (u : Terms) (s : ℂ) : ℂ := exp (∑' x : Nat.Primes × ℕ+, u x.1 x.2 / (x.2 : ℕ) * ((x.1 : ℕ) : ℂ) ^ (-((x.2 : ℕ) * s)))
def IsSmall (u : Terms) : Prop := (∃ D : ℝ, ∀ p j, ‖u p j‖ ≤ D * √((p : ℕ) : ℝ) ^ (j : ℕ)) ∧
  ∀ p : Nat.Primes, ∃ A B : Multiset ℂ, (∀ z ∈ A + B, ‖z‖ ^ 2 < (p : ℕ)) ∧ ∀ j : ℕ+, u p j = ps j A - ps j B
def NoZerosOrPolesAtLargeHeight (h : ℂ → ℂ) : Prop := Meromorphic h ∧ ∃ T : ℝ, ∀ s : ℂ, T < |s.im| → meromorphicOrderAt h s = 0
def HasFunctionalEquation₂ (u u' : Terms) (h : ℂ → ℂ) : Prop := IsSmall u ∧ IsSmall u' ∧ NoZerosOrPolesAtLargeHeight h ∧ ∃ L L' : ℂ → ℂ, Meromorphic L ∧ Meromorphic L' ∧
  (∀ s : ℂ, 2 < s.re → L s = EulerProductOfTerms u s ∧ L' s = EulerProductOfTerms u' s) ∧ (fun s => L (1 - s)) =ᶠ[codiscrete ℂ] h * L'
def IsEnt (u : Terms) (Λ : ℂ → ℂ) : Prop := Differentiable ℂ Λ ∧ (∀ s : ℂ, 2 < s.re → Λ s = EulerProductOfTerms u s) ∧
  ∀ a : ℝ, ∃ (C : ℝ) (n : ℕ), ∀ s : ℂ, |s.re| ≤ a → ‖Λ s‖ ≤ C * (1 + |s.im|) ^ n
def HasEntireContinuation (u : Terms) : Prop := ∃ Λ, IsEnt u Λ
def dirichletCharacterTerms {m : ℕ} (χ : DirichletCharacter ℂ m) : Terms := fun p j => χ (p : ℕ) ^ (j : ℕ)
def IsRoot (k K : Type) [Field k] [Field K] [Algebra k K] (ℓ : ℕ) : Prop := Module.finrank k K = 2 ∧ ∃ z : K, z ^ 2 = -ℓ ∧ z ∉ Set.range (algebraMap k K)
end GeneralLinearForms.Converse
