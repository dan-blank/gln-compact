import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedSections.PointMinusOne
import AnabelianGeometry.Foundations.Statements.TraceFunctions.Part01
import AnabelianGeometry.Foundations.PadicHodgeTheory.HodgeTate.RepresentationFromTrace
noncomputable section
open Classical Matrix Filter NumberField
namespace PadicSections.G.FrobeniusTraceSquares
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
section D
variable {l : ℕ} [Fact l.Prime]
def Xq (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (t : AbsoluteGaloisGroupRat₄ → ℂ_[l]) : Prop :=
  ∃ (N c : ℕ) (E : IntermediateField ℚ (HE.Cl ℚ)), N ≠ 0 ∧ l ∣ N ∧ FiniteDimensional ℚ E ∧ ∀ g ∈ W, ∀ u : ValuationSubring (HE.Cl ℚ), u ≠ ⊤ →
    (N : 𝓞 (Fx W)) ∉ pu W u → (HE.InertAt g u → t g = 2) ∧
      (IsFrobeniusAtValuationSubring W g u → ∃ b, HenniartAlgebraicCharacters.IsIntegerWithBoundedConjugates E ((Ideal.absNorm (pu W u) : ℝ) ^ c) b ∧ t g ^ 2 = ι b)
def Two (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (k : FinitePadicSubfield l) (ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l]) : Prop := l ≠ 2 ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W ∧
  IsOpenSubgroupMatrixRep W (fun g => diagonal (ψ g)) ∧ (∀ g ∈ W, ψ g 0 ∈ k.1 ∧ ψ g 0 * ψ g 1 = cc l g) ∧ Xq ι W fun g => ψ g 0 + ψ g 1
end D
def K1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (k : FinitePadicSubfield l) (ψ : AbsoluteGaloisGroupRat₄ → Fin 2 → ℂ_[l]), Two ι W k ψ →
  ∃ (N c i : ℕ) (E : IntermediateField ℚ (HE.Cl ℚ)) (φ : Ideal (𝓞 (Fx W)) →* HE.Cl ℚ), N ≠ 0 ∧ l ∣ N ∧ 0 < i ∧ FiniteDimensional ℚ E ∧
    (∀ g ∈ W, ∀ u, IsFrobeniusAtValuationSubring W g u → (N : 𝓞 (Fx W)) ∉ pu W u → ι (φ (pu W u)) = ψ g 0 ^ (2 * i)) ∧
    HenniartAlgebraicCharacters.IsCongruenceCharacter N (fun ν : 𝓞 (Fx W) => ι (φ (Ideal.span {ν}))) ∧ ∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 →
      ι (φ 𝔭) ∈ k.1 ∧ HenniartAlgebraicCharacters.IsIntegerWithBoundedConjugates ⊤ ((Ideal.absNorm 𝔭 : ℝ) ^ c) (φ 𝔭) ∧ ∃ s ∈ E, ∃ t ∈ E, φ 𝔭 ^ 2 = s * φ 𝔭 + t
def K2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (n : (L →+* HE.Cl ℚ) → ℤ), IsTotallyReal L → N ≠ 0 →
  (∀ ε : (𝓞 L)ˣ, (N : 𝓞 L) ∣ (ε : 𝓞 L) - 1 → ∏ τ, τ ((ε : 𝓞 L) : L) ^ n τ = 1) → ∀ τ τ', n τ = n τ'
end PadicSections.G.FrobeniusTraceSquares
