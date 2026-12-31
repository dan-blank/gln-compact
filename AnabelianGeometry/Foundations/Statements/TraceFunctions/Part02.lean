import Mathlib
import AnabelianGeometry.Foundations.Statements.TraceFunctions.FrobeniusSquares
noncomputable section
open Classical Matrix Filter NumberField
namespace PadicSections.G.FrobeniusTraceCharacters
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
section D
variable {l : ℕ} [Fact l.Prime]
def IsDegreeOneFrobenius (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (N : ℕ) (g : AbsoluteGaloisGroupRat₄) (u : ValuationSubring (HE.Cl ℚ)) (π : 𝓞 (Fx H)) : Prop :=
  g ∈ H ∧ IsFrobeniusAtValuationSubring H g u ∧ pu H u = Ideal.span {π} ∧ (nm π).Prime ∧ (N : 𝓞 (Fx H)) ∣ π - 1
def IsCharacterOfType (ι : HE.Cl ℚ →+* ℂ_[l]) (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (θ : AbsoluteGaloisGroupRat₄ → ℂ_[l]) (n : (Fx H →+* HE.Cl ℚ) → ℤ) : Prop :=
  IsOpenSubgroupMatrixRep H (fun g => !![θ g]) ∧ ∃ N i : ℕ, N ≠ 0 ∧ 0 < i ∧ ∀ g u π, IsDegreeOneFrobenius H N g u π → θ g ^ i = ι (∏ τ, τ (π : Fx H) ^ n τ) ^ i
def W0 (ι : HE.Cl ℚ →+* ℂ_[l]) (θ : AbsoluteGaloisGroupRat₄ → ℂ_[l]) : Prop := HasPureHodgeTateWeight (fun σ => !![θ (ProLSectionsOverRationals.rs ι σ)]) 0
def Two (H : Subgroup AbsoluteGaloisGroupRat₄) (k : FinitePadicSubfield l) (ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l]) : Prop :=
  IsOpenSubgroupMatrixRep H (fun g => diagonal (ψ g)) ∧ ∀ g ∈ H, ψ g 0 ∈ k.1 ∧ ψ g 0 * ψ g 1 = cc l g
end D
def KillsCongruenceUnits (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (n : (Fx H →+* HE.Cl ℚ) → ℤ) : Prop := ∃ N : ℕ, N ≠ 0 ∧
  ∀ ε : (𝓞 (Fx H))ˣ, (N : 𝓞 (Fx H)) ∣ (ε : 𝓞 (Fx H)) - 1 → ∏ τ, τ ((ε : 𝓞 (Fx H)) : Fx H) ^ n τ = 1
def A1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : HE.Cl ℚ →+* ℂ_[l]) (H : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx H)] (k : FinitePadicSubfield l) (ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l]), l ≠ 2 → Two H k ψ →
  FrobeniusTraceSquares.Xq ι H (fun g => ψ g 0 + ψ g 1) → ∃ (I : ℕ) (n : _), 0 < I ∧ IsCharacterOfType ι H (fun g => (ψ g 0 / ψ g 1) ^ I) n ∧ KillsCongruenceUnits H n
def N0 {l : ℕ} [Fact l.Prime] (m : ℕ) (y : PruferNode l 3) : Prop := ¬ Wall y ∧ l ^ (m + 2) • y = 0 ∧ CyclicCoverCharacterSums.ty y = 0
def W1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : HE.Cl ℚ →+* ℂ_[l]) (H : Subgroup AbsoluteGaloisGroupRat₄) (θ θ' : AbsoluteGaloisGroupRat₄ → ℂ_[l]) (i : ℕ), 0 < i → IsOpenSubgroupMatrixRep H (fun g => !![θ g]) →
  (∀ g ∈ H, θ g ^ i = θ' g) → W0 ι θ' → W0 ι θ
def C2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup AbsoluteGaloisGroupRat₄) (k : FinitePadicSubfield l) (r : AbsoluteGaloisGroupRat₄ → M2 l), IsOpenSubgroupMatrixRep H r → ¬ IsStronglyIrreducible₂ r →
  (∀ g ∈ H, HasEntriesInSubfield k (r g) ∧ (r g).det = cc l g ∧ (r g).trace ≠ 0) →
  (∀ W₁ : Subgroup AbsoluteGaloisGroupRat₄, IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) → ∃ g ∈ H ⊓ W₁, (r g).trace ^ 2 ≠ 4 * (r g).det) →
  ∃ k' ψ, Two H k' ψ ∧ ∀ g ∈ H, (r g).trace = ψ g 0 + ψ g 1
end PadicSections.G.FrobeniusTraceCharacters
