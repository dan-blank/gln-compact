import Mathlib
import AnabelianGeometry.Foundations.Statements.PointsAtInertPlaces.Part03

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def H2 (X : HE.Cl ℚ → Subgroup (HE.GK ℚ) → Prop) : Prop :=
  ∀ (π : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), π ^ 2 = -2 → (∀ g, g ∈ W ↔ g π = π) → X π W

def ForallSemilinearFieldData (X : HE.Cl ℚ → ∀ (W : Subgroup (HE.GK ℚ)) (M : Type) [Field M],
    (HE.Cl ℚ →+* M) → (W →* RingAut M) → M → Prop) : Prop :=
  H2 fun π W => ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : W →* RingAut M) (T : M), IsCompatibleSmoothAction S₂ κ σ T →
    X π W M κ σ T

def B1 : Prop := H2 fun _ W => IsOpen (W : Set (HE.GK ℚ)) ∧ (∃ g ∈ W, IsDegreeOneFrobeniusOffS₂ S₂ 3 g) ∧
  (∀ (n k : ℕ) (D : W → ZMod (2 ^ n)), IsContinuousAdditiveCharacterOffS S₂ W D → k ≤ n → (∀ g : W, IsDegreeOneFrobeniusOffS₂ S₂ 3 g.1 → 2 ^ k ∣ (D g).val) →
    ∀ g, 2 ^ k ∣ (D g).val) ∧
  (∀ ψ : W →* ℤˣ, IsUnramifiedQuadraticCharacter S₂ W ψ → (∀ g : W, IsDegreeOneFrobeniusOffS₂ S₂ 3 g.1 → ψ g = 1) → ψ = 1) ∧
  ∃ g : W, IsDegreeOneFrobeniusOffS₂ S₂ 17 g.1 ∧ ∀ ψ : W →* ℤˣ, IsUnramifiedQuadraticCharacter S₂ W ψ → ψ g = 1 → ψ = 1 ∨ IsSquareRootCharacter W (-1) ψ

def B3 : Prop := ForallSemilinearFieldData fun _ _ M _ κ σ T => (∃ θ : M, IsFixedRootOfQuotient κ σ 2 (-1) (1 - T) θ) ∧
  ∃ y θ : M, (y = T ∨ y = 1 - T ∨ y * T = T - 1) ∧ IsFixedRootOfQuotient κ σ 4 (-1) y θ

end UnramifiedTowerFamily
end G
end PadicSections
