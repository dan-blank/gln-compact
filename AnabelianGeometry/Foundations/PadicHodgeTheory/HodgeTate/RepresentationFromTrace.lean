import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.HodgeTate.IdempotentLifting
noncomputable section
open Classical Matrix Filter NumberField
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory
open RealQuadraticModularity (Fx)
section D
variable {l : ℕ} [Fact l.Prime]
def IsOddCyclotomicDeterminantRep (W : Subgroup AbsoluteGaloisGroupRat₄) (m : ℕ) (ρ : AbsoluteGaloisGroupRat₄ → M2 l) : Prop := IsOpenSubgroupMatrixRep W ρ ∧ ∀ g ∈ W, (ρ g).det = cc l g ^ (1 + 2 * m) ∧ ‖cc l g - 1‖ < 1
def okG (W : Subgroup AbsoluteGaloisGroupRat₄) (m : ℕ → ℕ) (L : ℂ_[l] → (AbsoluteGaloisGroupRat₄ → M2 l) → Prop) (n : ℕ) (la : ℂ_[l]) (e : AbsoluteGaloisGroupRat₄ → ℂ_[l]) : Prop :=
  ∃ ρ, IsOddCyclotomicDeterminantRep W (m n) ρ ∧ (∀ g ∈ W, (ρ g).trace = e g) ∧ L la ρ
def HasTraceOfRepresentationWith (k : FinitePadicSubfield l) (W : Subgroup AbsoluteGaloisGroupRat₄) (L : ℂ_[l] → (AbsoluteGaloisGroupRat₄ → M2 l) → Prop) (la : ℂ_[l]) (ρ : AbsoluteGaloisGroupRat₄ → M2 l) : Prop := la ∈ k.1 ∧ IsOpenSubgroupMatrixRep W ρ ∧
  (HasNoInvariantLine W ρ ∨ ∀ g ∈ W, (ρ g).IsDiag) ∧ ∃ ρ', L la ρ' ∧ ∀ g ∈ W, HasEntriesInSubfield k (ρ g) ∧ (ρ g).trace = (ρ' g).trace
def GaloisRepLocalCondition (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) (k₁ : FinitePadicSubfield l) (η : Au l → ℂ_[l]) (L : ℂ_[l] → (AbsoluteGaloisGroupRat₄ → M2 l) → Prop) : Prop :=
  IsCharacterCocycleOver k₁ η ∧ HasPureHodgeTateWeight (fun σ => !![η σ ^ 2 * chi σ]) 0 ∧ (∀ σ, IsIsometryFixingField k₁ σ → ProLSectionsOverRationals.rs ι σ ∈ W) ∧ ∀ (k : FinitePadicSubfield l) (q : ℕ), k₁.1 ≤ k.1 →
    ∃ (i : ℕ) (c : ℂ_[l]), 0 < i ∧ c ≠ 0 ∧ c ∈ k.1 ∧ ∀ la ρ, HasTraceOfRepresentationWith k W L la ρ →
      (∃ y ≠ 0, ∀ σ, IsIsometryFixingField k σ → σ ∘ y = y ᵥ* (η σ • ρ (ProLSectionsOverRationals.rs ι σ))) ∧
      ∀ (B : Type) [Field B] (O : ValuationSubring B) sh ϖ (R : Type) [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R),
        ∃ y ≠ 0, D.IsPeriodRow (fun σ => η σ • ρ (ProLSectionsOverRationals.rs ι σ)) ((c * la ^ i) • 1) y
def IsLimitOfSystems (k : FinitePadicSubfield l) (W : Subgroup AbsoluteGaloisGroupRat₄) (m : ℕ → ℕ) (L : ℂ_[l] → (AbsoluteGaloisGroupRat₄ → M2 l) → Prop) (r : AbsoluteGaloisGroupRat₄ → M2 l) {R : ℕ}
    (Z : EigensystemLimitData k (· ∈ W) (okG W m L) (fun g => (r g).trace) R) : Prop :=
  l ≠ 2 ∧ IsOddCyclotomicDeterminantRep W 0 r ∧ (∀ n, l ^ n ∣ m n) ∧ ∀ g ∈ W, HasEntriesInSubfield k (r g) ∧ IsNilpotent (Z.T₀ g - (r g).trace • 1)
end D
def PartialWeightOneLimitReduction : Prop := SolubleBaseChangeStatement → HilbertGaloisRepExists → ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) ι W r, HasPartialWeightOneForm j ι W r → ∀ W₁ : Subgroup AbsoluteGaloisGroupRat₄, IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) →
  ∃ W₂ ≤ W₁, ∃ k m L η R Z, GaloisRepLocalCondition ι W₂ k η L ∧ IsLimitOfSystems (R := R) k W₂ m L r Z
def HBa : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) W m L r (R : ℕ) (Z : EigensystemLimitData k (· ∈ W) (okG W m L) (fun g => (r g).trace) R), IsLimitOfSystems k W m L r Z → ∀ ι η, GaloisRepLocalCondition ι W k η L → HasNoInvariantLine W r → IsProjectivelyTrivial fun σ => r (ProLSectionsOverRationals.rs ι σ)
end PadicSections.G.HilbertFormsHodgeTate
