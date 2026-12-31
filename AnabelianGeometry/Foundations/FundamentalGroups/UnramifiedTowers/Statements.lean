import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.FieldWithAction
import AnabelianGeometry.Foundations.GaloisRepresentations.TowerPoints.RootOfUnityValues
import AnabelianGeometry.Foundations.Curves.TowerPoints.Chains
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.LocallyCuspidal

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def L0 : Prop := ForallOpenSubgroupPlaceData fun K _ _ S W => ∀ (W' : Subgroup (HE.GK K)) (δ : HE.Cl K)
  (u₀ : ValuationSubring (HE.Cl K)) (ψ : W' →* ℤˣ), One S W W' δ u₀ → IsUnramifiedQuadraticCharacter S W' ψ →
    ∃ χ : W →* ℤˣ, IsUnramifiedQuadraticCharacter S W χ ∧ (∀ τ : W, FixesElementAndPlace δ u₀ τ.1 → χ τ = 1) ∧
      (∀ (p : ℕ) (g : W), (∀ h : W', IsDegreeOneFrobeniusOffS₂ S p h.1 → ψ h = 1) → IsDegreeOneFrobeniusOffS₂ S p g.1 → g.1 δ = δ → χ g = 1) ∧
      (χ = 1 → ∃ ψ' : W →* ℤˣ, IsUnramifiedQuadraticCharacter S W ψ' ∧ ∀ (g : W) (h : W'), g.1 = h.1 → ψ' g = ψ h)

def Q2 : Prop := Nonempty (HE.Cl ℚ →+* ℂ) ∧ ∀ φ : HE.Cl ℚ →+* ℂ, ∃ c : HE.GK ℚ,
  (∀ a, φ (c a) = (starRingEnd ℂ) (φ a)) ∧ c * c = 1 ∧ ∀ W : Subgroup (HE.GK ℚ), c ∈ W → NegOneNotSumTwoSquaresInFixedField W

def R7 : Prop := ∀ (q : ℕ) (δ : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), q % 8 = 7 →
  δ ^ 2 = -(q : HE.Cl ℚ) → (∀ g, g ∈ W ↔ g δ = δ) → NegOneNotSumTwoSquaresInFixedField W

end UnramifiedTowerFamily
end G
end PadicSections
