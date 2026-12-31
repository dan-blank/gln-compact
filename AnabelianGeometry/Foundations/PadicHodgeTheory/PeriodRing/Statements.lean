import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.HodgeTate.MainStatement
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R : Type}
structure IsStrictRingLocalization [CommRing R] (sh : B →*₀ ℂ_[l]) (ϖ : k.1) (q : ℕ) (al : k.1 →+* R) (A : Subring R) (pr : A →+* O) (te : O →* A)
    (θ : R →+* ℂ_[l]) : Prop where
  gen : (∀ y, ∃ a ∈ A, ∃ c, y = al c * a) ∧ ∀ y, (∀ n, ∃ b ∈ A, y = al ϖ ^ n * b) → y = 0
  cst : ∀ c : k.1, θ (al c) = c ∧ (‖(c : ℂ_[l])‖ ≤ 1 → al c ∈ A)
  str : (∀ b, pr (te b) = b ∧ θ (te b) = sh b) ∧ (∀ a : A, ‖θ a‖ ≤ 1 ∧ (pr a = 0 ↔ ∃ b ∈ A, a.1 = al ϖ * b)) ∧
    ∀ a : ℕ → A, ∃ s : R, ∀ N, ∃ b ∈ A, s = ∑ n ∈ Finset.range N, al ϖ ^ n * a n + al ϖ ^ N * b
  lft : ∀ g : O →+* O, (∀ (c : k.1) h, g (pr ⟨al c, h⟩) = pr ⟨al c, h⟩) → ∃ G : R →+* R, (∀ c, G (al c) = al c) ∧
    ∀ a : A, ∃ h : G a ∈ A, pr ⟨_, h⟩ = g (pr a)
variable [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R)
def BmaxPeriodRing.IsTeichmullerThetaPair (te : O →* D.A) (θ : R →+* ℂ_[l]) : Prop :=
  (∀ b, D.pr (te b) = b ∧ θ (te b) = sh b) ∧ (∀ c, θ (D.al c) = c) ∧ ∀ y, ‖θ y‖ ≤ ‖y‖
structure BmaxPeriodRing.PeriodLimitHypotheses (θ : R →+* ℂ_[l]) (X : R) (u : Au l → R) : Prop where
  th : (∀ c, θ (D.al c) = c) ∧ (∀ z, ∃ y, θ y = z ∧ ‖(ϖ : ℂ_[l])‖ * ‖y‖ ≤ ‖z‖) ∧
    ∀ y, ‖θ y‖ ≤ ‖y‖ ∧ ‖D.Φ y‖ ≤ ‖y‖ ∧ ‖X * y‖ = ‖y‖ ∧ (θ y = 0 ↔ X ∣ y)
  ga : ∀ σ, IsIsometryFixingField k σ → D.ac σ X = u σ * X ∧ ∀ y, θ (D.ac σ y) = σ (θ y) ∧ ‖D.ac σ y‖ ≤ ‖y‖ ∧ D.Φ (D.ac σ y) = D.ac σ (D.Φ y)
  tw : (∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => ‖θ (u σ) - 1‖ ≤ ε) ∧ ∃ m > 0, ∃ b ≠ (0 : ℂ_[l]), ∀ σ, IsIsometryFixingField k σ → θ (u σ) ^ m * σ b = chi σ * b
  pp : ∀ (i : ℕ) y w, ‖y‖ ≤ 1 → ‖D.Φ y - X ^ (2 * i) * w‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (2 * i) → ‖D.Φ y‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ i
def Cv {n P : Type} (Q : P → Prop) (U : ℕ → P → Matrix n n ℂ_[l]) (U₀ : P → Matrix n n ℂ_[l]) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ p, Q p → EntriesNormLe₁₆ (U i p - U₀ p) ε
end D
def U0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l), IsClosed (k.1 : Set ℂ_[l]) ∧ IsCompact {c | c ∈ k.1 ∧ ‖c‖ ≤ 1} ∧
  ∃ ϖ q, IsUniformizerWithResiduePower k ϖ q ∧ (∀ a ∈ k.1, a ≠ 0 → ∃ i : ℤ, ‖a‖ = ‖(ϖ : ℂ_[l])‖ ^ i) ∧ ∃ ζ ∈ k.1, ζ ^ q = ζ ∧ ∀ a ∈ k.1, ‖a‖ = 1 → ∃ i : ℕ, ‖a - ζ ^ i‖ < 1
def M1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (θ₀ : WittVector l O →+* ℂ_[l]) (k : FinitePadicSubfield l) ϖ q,
  IsTiltOf O sh θ₀ → IsUniformizerWithResiduePower k ϖ q → ∃ (R : Type) (_ : CommRing R) (al : k.1 →+* R) (A : Subring R) (pr : A →+* O) (te : _) (θ : _), IsStrictRingLocalization sh ϖ q al A pr te θ
def RegularSequenceIdealPowers : Prop := ∀ (A O : Type) [CommRing A] [CommRing O] [IsDomain O] (pr : A →+* O) (p T : A), (∀ a, pr a = 0 ↔ p ∣ a) → (∀ a, p * a = 0 → a = 0) →
  pr T ≠ 0 → (∀ n a, (p * a ∈ Ideal.span {p, T} ^ (n + 1) ∨ T * a ∈ Ideal.span {p, T} ^ (n + 1)) → a ∈ Ideal.span {p, T} ^ n) ∧
  ((∀ a, (∀ n, p ^ n ∣ a) → a = 0) → (∀ b, (∀ n, pr T ^ n ∣ b) → b = 0) → ⨅ n, Ideal.span {p, T} ^ n = ⊥)
def BmaxPeriodRingExistence : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) ϖ q, IsUniformizerWithResiduePower k ϖ q → ∃ (B : Type) (_ : Field B) (O : ValuationSubring B) (sh : B →*₀ ℂ_[l])
  (R : Type) (_ : NormedCommRing R) (D : BmaxPeriodRing O sh k ϖ q R) (te : _) (θ : _), D.IsTeichmullerThetaPair te θ
def B1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) te θ, D.IsTeichmullerThetaPair te θ →
  (∀ b, D.Φ (te b) = te b ^ q) ∧ (∀ y, ‖D.Φ y‖ ≤ ‖y‖) ∧ ∀ σ, IsIsometryFixingField k σ → (∃ g : O →+* O, ∀ b, sh (g b) = σ (sh b) ∧ D.ac σ (te b) = te (g b)) ∧
    ∀ y, θ (D.ac σ y) = σ (θ y) ∧ ‖D.ac σ y‖ ≤ ‖y‖ ∧ D.Φ (D.ac σ y) = D.ac σ (D.Φ y)
def B2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) te θ (t : O) (X : R), D.IsTeichmullerThetaPair te θ → sh t = ϖ →
  D.al ϖ * X = D.al ϖ - te t → (∀ y, ‖X * y‖ = ‖y‖ ∧ (θ y = 0 ↔ X ∣ y) ∧
    (‖y‖ ≤ 1 ↔ y ∈ closure (Subring.closure (insert X (D.A : Set R)) : Set R))) ∧
  ∀ (i : ℕ), ∀ a ∈ D.A, X ^ i ∣ a → ∃ b ∈ D.A, a = (D.al ϖ * X) ^ i * b
def B3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) te θ (t : O) (X : R) (u : Au l → R), D.IsTeichmullerThetaPair te θ → sh t = ϖ →
  D.al ϖ * X = D.al ϖ - te t → (∀ σ, IsIsometryFixingField k σ → D.ac σ X = u σ * X) →
  (∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => ‖θ (u σ) - 1‖ ≤ ε) ∧ ∃ m > 0, ∃ b ≠ (0 : ℂ_[l]), ∀ σ, IsIsometryFixingField k σ → θ (u σ) ^ m * σ b = chi σ * b
def B4 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R) te θ, D.IsTeichmullerThetaPair te θ → ∃ X u, D.PeriodLimitHypotheses θ X u
end PadicSections.G.HilbertFormsHodgeTate
