import Mathlib
import AnabelianGeometry.Foundations.Statements.PointsAtInertPlaces.UniformiserRootInertia
import AnabelianGeometry.Foundations.Statements.PointsAtInertPlaces.CayleyMap

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def InertPlaceElementCondition (n : ℕ) (A : Set (HE.Cl ℚ)) (τ : HE.Cl ℚ) (h : HE.GK ℚ) (R : ℕ) : Prop :=
  ∃ (f : HE.Cl ℚ → HE.Cl ℚ) (r : HE.Cl ℚ → ℕ),
    (∀ ζ ∈ A, f ζ ^ 2 ^ (n + 1) * (1 - ζ) = 1 - ζ * τ ∧ h (f ζ) = h ζ ^ r ζ * f (h ζ)) ∧
      R = ∑ᶠ ζ ∈ A, r ζ

def TwoPowerResidueClass (n : ℕ) (A : Set (HE.Cl ℚ)) (τ : HE.Cl ℚ) (h : HE.GK ℚ) : ZMod (2 ^ (n + 1)) :=
  Classical.epsilon fun d => ∃ R, InertPlaceElementCondition n A τ h R ∧ d = (R : ZMod (2 ^ (n + 1)))

def IsStableRootsOfNegOne (n : ℕ) (A : Set (HE.Cl ℚ)) (τ : HE.Cl ℚ) (h : HE.GK ℚ) : Prop :=
  (∀ ζ ∈ A, ζ ^ 2 ^ n = -1 ∧ h ζ ∈ A) ∧ h τ = τ ∧ τ ^ 2 ^ n ≠ -1

def HS (X : ℕ → Set (HE.Cl ℚ) → HE.Cl ℚ → HE.GK ℚ → Prop) : Prop :=
  ∀ n A τ h, IsStableRootsOfNegOne n A τ h → X n A τ h

def E1 : Prop := HS fun n A τ h => (∃ R, InertPlaceElementCondition n A τ h R) ∧
  ∀ R, InertPlaceElementCondition n A τ h R → TwoPowerResidueClass n A τ h = (R : ZMod (2 ^ (n + 1)))

def E2 : Prop := HS fun n A τ h => TwoPowerResidueClass n A 1 h = 0 ∧ TwoPowerResidueClass n A τ (h * h) = 2 * TwoPowerResidueClass n A τ h ∧
  ∀ γ : HE.GK ℚ, (∀ ζ ∈ A, γ ζ = ζ) → TwoPowerResidueClass n A (γ τ) (γ * h * γ⁻¹) = TwoPowerResidueClass n A τ h

def E3 : Prop := HS fun n A τ h => 1 ≤ n → τ ≠ 0 → (∀ ζ ∈ A, ζ⁻¹ ∈ A) →
  TwoPowerResidueClass n A τ h + TwoPowerResidueClass n A τ⁻¹ h = 0

def SmallPrimesPlaceCondition {M : Type} [Field M] (κ : HE.Cl ℚ →+* M) {W : Subgroup (HE.GK ℚ)} (σ : W →* RingAut M) (T : M) :
    Prop :=
  ∀ p ∈ ({3, 5, 7} : Set ℕ), ∀ u : ValuationSubring (HE.Cl ℚ), u.valuation (p : HE.Cl ℚ) < 1 →
    ∃ φ, HE.Fr p φ u 1 ∧ ∀ h : HE.GK ℚ, ∃ (V : ValuationSubring M) (a : HE.Cl ℚ),
      u.valuation a = 1 ∧ u.valuation (1 - a) = 1 ∧
      ∀ g : W, g.1 = h * φ * h⁻¹ ∨ g.1 = h * (φ * φ) * h⁻¹ → Kx κ σ (HE.act h u) V g T (h a)

def HoldsForIndexTwoData (X : ∀ (W : Subgroup (HE.GK ℚ)), HE.GK ℚ → HE.GK ℚ → ∀ (M : Type) [Field M],
    (HE.Cl ℚ →+* M) → (W →* RingAut M) → M → Prop) : Prop :=
  ∀ (W : Subgroup (HE.GK ℚ)) (γ c : HE.GK ℚ), IsIndexTwoSubgroupData W γ c →
    ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : W →* RingAut M) (T : M), IsCompatibleSmoothAction S₂ κ σ T → SmallPrimesPlaceCondition κ σ T →
      X W γ c M κ σ T

def U0 : Prop := HoldsForIndexTwoData fun _ _ _ M _ κ σ T => ∀ (k j l : ℕ) (y θ : M), y = T ∨ y = 1 - T →
  IsFixedRootOfQuotient κ σ (2 ^ k) ((-1) ^ j * 2 ^ l) y θ →
    ∀ n : ℕ, ∃ (j' m : ℕ) (θ' : M), IsFixedRootOfQuotient κ σ (2 ^ n) ((-1) ^ j' * 2 ^ m) θ θ'

def U1 : Prop := HoldsForIndexTwoData fun W _ _ M _ κ σ _ => ∀ (p f m : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ))
  (V : ValuationSubring M) (y : M) (a : HE.Cl ℚ), HE.Fr p g.1 u f → 1 ≤ p → 1 ≤ m →
    Kx κ σ u V g (y ^ m) a → u.valuation a = 1 → σ g y = y → V.valuation (y ^ (p ^ f - 1) - 1) < 1

def U3 : Prop := HoldsForIndexTwoData fun _ _ _ M _ κ σ T =>
  (∃ y θ : M, (y = T ∨ y = 1 - T ∨ y * T = T - 1) ∧ IsFixedRootOfQuotient κ σ 2 (-1) y θ) ∧
    ∀ θ : M, IsFixedRootOfQuotient κ σ 2 (-1) T θ → ∃ θ' : M, IsFixedRootOfQuotient κ σ 4 (-1) T θ'

end UnramifiedTowerFamily
end G
end PadicSections
