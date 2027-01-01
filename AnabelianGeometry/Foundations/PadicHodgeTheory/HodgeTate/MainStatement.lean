import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.QuasimodularAlgebraicity
import AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.LatticesAndSeries
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.OrbitSums
noncomputable section
open Classical Matrix Filter NumberField
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory
section F
variable {F : Type} [Field F] [NumberField F]
def G1 (F : Type) [Field F] [NumberField F] (M : ℕ) : Subgroup (SpecialLinearGroup (Fin 2) F) :=
  Subgroup.closure {γ | (∃ a d : 𝓞 F, γ 0 0 = 1 + M * (a : F) ∧ γ 1 1 = 1 + M * (d : F)) ∧ γ 0 1 ∈ HilbertQuasimodularForms.dual (⊤ : Ideal (𝓞 F)) ∧
    ∀ ξ ∈ HilbertQuasimodularForms.dual (⊤ : Ideal (𝓞 F)), ∃ c : 𝓞 F, γ 1 0 * ξ = M * (c : F)}
variable {l : ℕ} [Fact l.Prime] 
end F
section B
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B]
def IsUniformizerWithResiduePower (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) : Prop := ϖ ≠ 0 ∧ ‖(ϖ : ℂ_[l])‖ < 1 ∧ (∃ f > 0, q = l ^ f) ∧
  ∀ a ∈ k.1, (‖a‖ < 1 → ‖a‖ ≤ ‖(ϖ : ℂ_[l])‖) ∧ (‖a‖ ≤ 1 → ‖a ^ q - a‖ < 1)
structure BmaxPeriodRing (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type) [NormedCommRing R] where
  al : k.1 →+* R
  A : Subring R
  pr : A →+* O
  ac : Au l → R →+* R
  Φ : R →+* R
  uf : IsUniformizerWithResiduePower k ϖ q ∧ (∃ θ : WittVector l O →+* ℂ_[l], IsTiltOf O sh θ) ∧ CompleteSpace R ∧ IsUltrametricDist R
  nr : ∀ y : R, (∀ c, ‖al c * y‖ = ‖(c : ℂ_[l])‖ * ‖y‖) ∧ (y ≠ 0 → ∃ i : ℤ, ‖y‖ = ‖(ϖ : ℂ_[l])‖ ^ i) ∧
    ∀ ε > (0 : ℝ), ∃ a ∈ A, ∃ c, ‖y - al c * a‖ ≤ ε
  cst : ∀ c : k.1, ‖(c : ℂ_[l])‖ ≤ 1 → ∃ h : al c ∈ A, ‖sh (pr ⟨_, h⟩) - c‖ < 1
  str : Function.Surjective pr ∧ (∀ a, pr a = 0 ↔ ∃ b ∈ A, a.1 = al ϖ * b) ∧
    ∀ a : ℕ → A, ∃ s : R, ∀ N, ∃ b ∈ A, s = ∑ n ∈ Finset.range N, al ϖ ^ n * a n + al ϖ ^ N * b
  idl : ∀ (a : A) (n : ℕ), ‖a.1‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n ↔ a ∈ Ideal.span {b : A | ‖sh (pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖} ^ n
  act : ∀ σ, IsIsometryFixingField k σ → Continuous (ac σ) ∧ (∀ c, ac σ (al c) = al c) ∧ ∃ g : B ≃+* B, (∀ b, sh (g b) = σ (sh b)) ∧
    ∀ a : A, ∃ h : ac σ a ∈ A, (pr ⟨_, h⟩ : B) = g (pr a)
  frb : Continuous Φ ∧ (∀ c, Φ (al c) = al c) ∧ ∀ a : A, ∃ h : Φ a ∈ A, pr ⟨_, h⟩ = pr a ^ q
variable {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R : Type} [NormedCommRing R]
end B
end PadicSections.G.HilbertFormsHodgeTate
