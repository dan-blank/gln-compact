import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LargeOrderCharacters : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∃ i₀ : ℕ, ∀ i ≥ i₀, ∃ (χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ) (J : Finset 𝒯.T'), orderOf χ = l ^ (2 * i) ∧
    𝒯.IsOrdinaryCharacter p l Ω χ ∧ ∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ Sab 𝒯.d 𝒯.ρ' (J : Set 𝒯.T') → χ g = 1

end PadicSections.G.Mv
