import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.NumberFields.JacobiSums.Valuations

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTowerPoints

def IsOddPlace (u : ValuationSubring (HE.Cl ℚ)) : Prop := u ≠ ⊤ ∧ u.valuation (2 : HE.Cl ℚ) = 1

def IsConjugationAndFrobeniusAtFive (c φ : HE.GK ℚ) : Prop :=
  c * c = 1 ∧ (∀ (ζ : HE.Cl ℚ) (n : ℕ), ζ ^ 2 ^ n = 1 → c ζ * ζ = 1) ∧
    ∃ u : ValuationSubring (HE.Cl ℚ), u ≠ ⊤ ∧ HE.Fr 5 φ u 1

def Q0 : Prop :=
  (∃ c φ : HE.GK ℚ, IsConjugationAndFrobeniusAtFive c φ) ∧
  (∃ (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)), u ≠ ⊤ ∧ HE.Fr 17 g u 1) ∧
  ∀ (p : ℕ) (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → u ≠ ⊤ → HE.Fr p g u 1 →
    u.valuation (p : HE.Cl ℚ) < 1 ∧
    ∀ h : HE.GK ℚ, ∃ u' : ValuationSubring (HE.Cl ℚ), u' ≠ ⊤ ∧ HE.Fr p (h * g * h⁻¹) u' 1

section

variable {M : Type} [Field M] (κ : HE.Cl ℚ →+* M) (σ : HE.GK ℚ →* RingAut M)

def Kv (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring M) (g : HE.GK ℚ) : Prop :=
  (∀ a, κ a ∈ V ↔ a ∈ u) ∧ ∀ y, σ g y ∈ V ↔ y ∈ V

def IsSquareResidueAtPlace (w : M) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring M) (g : HE.GK ℚ)
    (γ : HE.Cl ℚ) : Prop :=
  Kv κ σ u V g ∧ V.valuation (w ^ 2 - κ γ) < 1 ∧ u.valuation γ = 1 ∧ u.valuation (1 - γ) = 1

def TowerAtTwoHypotheses (c φ : HE.GK ℚ) (w : M) : Prop :=
  IsConjugationAndFrobeniusAtFive c φ ∧ (∀ g a, σ g (κ a) = κ (g a)) ∧ (∀ y, IsOpen {g | σ g y = y}) ∧
  (∀ g, σ g (w ^ 2) = w ^ 2) ∧ σ c w = -w ∧
  (∀ (n : ℕ) (τ : M), τ ^ 2 ^ n = (1 - w) / (1 + w) →
    (∃ y, y ^ 2 = τ) ∧ ∀ m : ℕ, ∃ y, y ^ 2 ^ m = 1 - τ) ∧
  (∀ (i : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)), IsOddPlace u → HE.InertAt i u →
    (∃ V : ValuationSubring M, Kv κ σ ⊤ V i ∧ V.valuation (w ^ 2 - 1) < 1) ∧
    ∃ V : ValuationSubring M, Kv κ σ ⊤ V i ∧ w ∉ V) ∧
  ∀ (p : ℕ) (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → p % 4 = 1 → u ≠ ⊤ →
    HE.Fr p g u 1 → ∃ (V : ValuationSubring M) (γ : HE.Cl ℚ), IsSquareResidueAtPlace κ σ w u V g γ

def IsSquareRootTower (w : M) (a : HE.Cl ℚ) (θ : ℕ → M) : Prop :=
  θ 0 * κ a = (1 - w) / (1 + w) ∧ ∀ n, θ (n + 1) ^ 2 = θ n

end

def A0 : Prop :=
  (∀ (u : ValuationSubring (HE.Cl ℚ)) (ζ : HE.Cl ℚ) (n : ℕ), u.valuation (2 : HE.Cl ℚ) = 1 →
    ζ ^ 2 ^ n = 1 → ζ ≠ 1 → u.valuation (1 - ζ) = 1) ∧
  ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring M),
    (∀ a, κ a ∈ V ↔ a ∈ u) →
    (∀ a, V.valuation (κ a) < 1 ↔ u.valuation a < 1) ∧
    ∀ (y : M) (m : ℕ), 1 ≤ m → ∀ a ∈ u, V.valuation (y ^ m - κ a) < 1 →
      ∃ γ ∈ u, γ ^ m = a ∧ V.valuation (y - κ γ) < 1

def A1 : Prop :=
  ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : HE.GK ℚ →* RingAut M) (c φ : HE.GK ℚ) (w : M),
    TowerAtTwoHypotheses κ σ c φ w →
  ∃ (i₀ : HE.Cl ℚ) (θ : ℕ → M),
    i₀ ^ 2 = -1 ∧ IsSquareRootTower κ w i₀ θ ∧ ∀ g : HE.GK ℚ, g i₀ = i₀ → ∀ n, σ g (θ n) = θ n

def A2 : Prop :=
  ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : HE.GK ℚ →* RingAut M) (c φ : HE.GK ℚ) (w : M),
    TowerAtTwoHypotheses κ σ c φ w →
  ∀ (i₀ : HE.Cl ℚ) (θ : ℕ → M),
    (i₀ ^ 2 = -1 ∧ IsSquareRootTower κ w i₀ θ ∧ ∀ g : HE.GK ℚ, g i₀ = i₀ → ∀ n, σ g (θ n) = θ n) →
    ∀ n : ℕ, ∃ f : HE.Cl ℚ → M,
      (∀ ζ, ζ ^ 2 ^ n = i₀ → f ζ ^ 2 ^ (n + 2) * (1 - κ ζ) = 1 - κ ζ * θ n) ∧
      ∀ g : HE.GK ℚ, g i₀ = i₀ → ∃ r : HE.Cl ℚ → ℕ,
        (∀ ζ, ζ ^ 2 ^ n = i₀ → σ g (f ζ) = κ (g ζ) ^ r ζ * f (g ζ)) ∧
        2 ^ (n + 2) ∣ ∑ᶠ ζ ∈ {ζ : HE.Cl ℚ | ζ ^ 2 ^ n = i₀}, r ζ

def A3 : Prop :=
  ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : HE.GK ℚ →* RingAut M) (c φ : HE.GK ℚ) (w : M),
    TowerAtTwoHypotheses κ σ c φ w →
  ∀ (p : ℕ) (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring M) (γ : HE.Cl ℚ),
    p.Prime → p % 4 = 1 → u ≠ ⊤ → HE.Fr p g u 1 → IsSquareResidueAtPlace κ σ w u V g γ → u.valuation (γ + 1) < 1

end TwoAdicTowerPoints
end G
end PadicSections
