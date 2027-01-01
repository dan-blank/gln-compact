import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.QuasimodularAlgebraicity
import AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.LatticeNeighbours
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.OrbitSums
noncomputable section
open Classical Matrix Filter NumberField
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
abbrev Qc := RealQuadraticModularity.Qb
section F
variable {F : Type} [Field F] [NumberField F]
def G1 (F : Type) [Field F] [NumberField F] (M : ℕ) : Subgroup (SpecialLinearGroup (Fin 2) F) :=
  Subgroup.closure {γ | (∃ a d : 𝓞 F, γ 0 0 = 1 + M * (a : F) ∧ γ 1 1 = 1 + M * (d : F)) ∧ γ 0 1 ∈ HilbertQuasimodularForms.dual (⊤ : Ideal (𝓞 F)) ∧
    ∀ ξ ∈ HilbertQuasimodularForms.dual (⊤ : Ideal (𝓞 F)), ∃ c : 𝓞 F, γ 1 0 * ξ = M * (c : F)}
def IsPolyGrowthPositiveCoeffs (A : 𝓞 F → Qc) : Prop := (∀ ν, A ν ≠ 0 → ν = 0 ∨ HilbertQuasimodularForms.Pos ν) ∧
  ∃ (C : ℝ) (c : ℕ), ∀ ν, ‖(A ν : ℂ)‖ ≤ (C * (1 + |((HilbertQuasimodularForms.Tr ν : ℤ) : ℝ)|)) ^ c
def IsHilbertModularFormCoeffs (Δ : Subgroup (SpecialLinearGroup (Fin 2) F)) (κ : HilbertQuasimodularForms.T F → ℤ) (A : 𝓞 F → Qc) : Prop :=
  IsPolyGrowthPositiveCoeffs A ∧ HilbertQuasimodularForms.IsHilbertModular Δ κ (HilbertQuasimodularForms.ev fun ν => (A ν : ℂ))
def pw (κ : HilbertQuasimodularForms.T F → ℤ) (ν : 𝓞 F) : Qc := epsilon fun b : Qc => (b : ℂ) = ∏ τ : HilbertQuasimodularForms.T F, ((τ (ν : F) : ℝ) : ℂ) ^ κ τ
def HeckeUOperator {R : Type} (μ : 𝓞 F) (A : 𝓞 F → R) : 𝓞 F → R := fun ν => A (μ * ν)
def HeckeVOperator {R : Type} [Zero R] (μ : 𝓞 F) (A : 𝓞 F → R) : 𝓞 F → R := fun ν => if h : μ ∣ ν then A h.choose else 0
def HeckeTOperator (κ : HilbertQuasimodularForms.T F → ℤ) (π : 𝓞 F) (A : 𝓞 F → Qc) : 𝓞 F → Qc := HeckeUOperator π A + pw (κ - 1) π • HeckeVOperator π A
def nm (π : 𝓞 F) : ℕ := Ideal.absNorm (Ideal.span {π})
def IsPositiveDegreeOnePrimeOneMod (N : ℕ) (π : 𝓞 F) : Prop := HilbertQuasimodularForms.Pos π ∧ (N : 𝓞 F) ∣ π - 1 ∧ (nm π).Prime
variable {l : ℕ} [Fact l.Prime] (j : Qc →+* ℂ_[l])
def IsBoundedCoeffsOver (Ω : IntermediateField ℚ Qc) (A : 𝓞 F → Qc) : Prop := (∀ ν, A ν ∈ Ω) ∧ ∃ K : ℝ, ∀ ν, ‖j (A ν)‖ ≤ K
def IsSmallSlopeEigenform (M N : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) (ω : 𝓞 F) (la : Qc) (a : 𝓞 F → Qc) : Prop := ‖j (pw (κ - 2) ω)‖ < ‖j la‖ ^ 2 ∧
  ∃ A ≠ 0, IsHilbertModularFormCoeffs (G1 F M) κ A ∧ HeckeUOperator ω A = la • A ∧ ∀ π, IsPositiveDegreeOnePrimeOneMod N π → HeckeTOperator κ π A = a π • A
def HeckeSemisimplicity (M N : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) (ω : 𝓞 F) : Prop := ∀ A (c : Qc), IsHilbertModularFormCoeffs (G1 F M) κ A →
  (∀ π, IsPositiveDegreeOnePrimeOneMod N π → HeckeTOperator κ π (HeckeTOperator κ π A - c • A) = c • (HeckeTOperator κ π A - c • A) → HeckeTOperator κ π A = c • A) ∧
  (‖j (pw (κ - 2) ω)‖ < ‖j c‖ ^ 2 → HeckeUOperator ω (HeckeUOperator ω A - c • A) = c • (HeckeUOperator ω A - c • A) → HeckeUOperator ω A = c • A)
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
