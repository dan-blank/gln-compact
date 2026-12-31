import Mathlib
import AnabelianGeometry.Foundations.FuchsianUniformization.Statement
import AnabelianGeometry.Foundations.Statements.CanonicalModel.Reciprocity
noncomputable section
open Classical UpperHalfPlane NumberField IsDedekindDomain Topology
open scoped MatrixGroups
namespace PadicSections.G.ShimuraCanonicalModel
open PadicSections.Fuchs (FiniteAdelesOf₂ FiniteAdelicQuaternionAlgebra co IsIntegralQuaternion IsQuaternionUnitOneModLevel mr IsRationalImage IsTowerMeromorphicFunction MeromorphicFunctionField₂ IsCocompactFuchsian HasCentralStabilizer A3)
abbrev Qb : Type := algebraicClosure ℚ ℂ
def IsPadicPlaceOfComplex (p : ℕ) (O : ValuationSubring ℂ) : Prop := ∃ (_ : Fact p.Prime) (j : ℂ →+* ℂ_[p]), (∀ c, c ∈ O ↔ ‖j c‖ ≤ 1) ∧ ∀ z, z ∈ j.range ↔ IsAlgebraic ℚ_[p] z
abbrev AbsoluteGaloisGroupRationals : Type := Qb ≃ₐ[ℚ] Qb
def IsFrobeniusAtValuation₂ {Ω : Type} [Field Ω] [Algebra ℚ Ω] (p : ℕ) (u : ValuationSubring Ω) (σ : Ω ≃ₐ[ℚ] Ω) : Prop := p.Prime ∧ u.valuation (p : Ω) < 1 ∧ ∀ z ∈ u, u.valuation (σ z - z ^ p) < 1
def jj (g : SL(2, ℝ)) (h : ℍ) : ℂ := ((g 1 0 : ℝ) * (h : ℂ) + (g 1 1 : ℝ)) ^ 2
structure ShimuraDatum (G : Type) [Group G] where
  De : Subgroup (G × SL(2, ℝ))
  Z : Subgroup G
  V : ℕ+ → Subgroup G
  L : IntermediateField ℚ Qb
  pi : ℍ → ValuationSubring Qb → G
namespace ShimuraDatum
variable {G M : Type} [Group G] [Field M] [Algebra ℂ M] (S : ShimuraDatum G) (X : MeromorphicFunctionField₂ M)
def U (N : ℕ+) : Subgroup G := S.V N ⊔ S.Z
def E (h : ℍ) : IntermediateField ℚ Qb := S.L ⊔ IntermediateField.adjoin ℚ {c | ∃ d ∈ S.De, d.2 • h = h ∧ (c : ℂ) = jj d.2 h}
def W (h : ℍ) : Subgroup AbsoluteGaloisGroupRationals := (S.E h).fixingSubgroup
end ShimuraDatum
def PlaceLiesOverIdeal {Ω : Type} [Field Ω] [Algebra ℚ Ω] {K : IntermediateField ℚ Ω} (u : ValuationSubring Ω) (𝔮 : Ideal (𝓞 K)) : Prop :=
  𝔮 ≠ ⊥ ∧ ∀ c : 𝓞 K, u.valuation ((c : K) : Ω) < 1 ↔ c ∈ 𝔮
def AuxiliaryPrimeCharacterProperty (Ω : Type) [Field Ω] [Algebra ℚ Ω] (l : ℕ) : Prop := ∀ (K : IntermediateField ℚ Ω) [NumberField K] (ψ : K.fixingSubgroup →* ℂˣ) (ζ : K) (u : ValuationSubring Ω)
  (𝔮 𝔪 : Ideal (𝓞 K)) (σ : K.fixingSubgroup) (n : ℕ), IsTotallyComplex K → IsOpen (ψ.ker : Set K.fixingSubgroup) → ψ ^ l = 1 → IsPrimitiveRoot ζ l → PlaceLiesOverIdeal u 𝔮 → ¬ 𝔪 ≤ 𝔮 →
  (∀ z, σ.1 z ∈ u ↔ z ∈ u) → ψ σ ≠ 1 → n ≠ 0 → ∃ (ν : 𝓞 K) (p k e : ℕ) (u' : _) (σ' : K.fixingSubgroup) (𝔮' 𝔞 : Ideal (𝓞 K)), ν ≠ 0 ∧ ν - 1 ∈ 𝔪 ∧ IsFrobeniusAtValuation₂ p u' σ'.1 ∧ ¬ p ∣ n ∧
    PlaceLiesOverIdeal u' 𝔮' ∧ ψ σ' ≠ 1 ∧ ¬ l ∣ k ∧ Ideal.span {ν} = 𝔮' ^ k * 𝔮 ^ e * 𝔞 ^ l
structure IndefiniteQuaternionData {L : Type} [Field L] (a b : 𝓞 L) where
  τ : L →+* ℝ
  τ' : L →+* Qb
  s : ℝ
  ok : IsTotallyReal L ∧ (∀ x, (τ' x : ℂ) = τ x) ∧ s ^ 2 = τ a ∧ (∀ σ : L →+* ℝ, σ ≠ τ → σ a < 0 ∧ σ b < 0) ∧
    ∀ x : Fin 4 → 𝓞 L, x 0 ^ 2 - a * x 1 ^ 2 - b * x 2 ^ 2 + a * b * x 3 ^ 2 = 0 → x = 0
end PadicSections.G.ShimuraCanonicalModel
