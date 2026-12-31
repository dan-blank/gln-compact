import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs


namespace PadicSections
namespace G

variable {G' G : Type} [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]

def IsProRElement (r : ℕ) (y : G') : Prop :=
  ∀ M : Subgroup G', IsOpenNormalSubgroup M → ∃ k : ℕ, y ^ (r ^ k) ∈ M

def IsOpenKernelCharOn (r : ℕ) (N : Subgroup G) (be : G → ZMod r) : Prop :=
  (∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y) ∧ IsOpen {x : G | x ∈ N ∧ be x = 0}

def HasVirtualCharForPrimes (D : ProfiniteCorrespondenceDatum G' G) (PR : Set ℕ) : Prop :=
  ∀ r ∈ PR, ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → Nat.card (G ⧸ N) < r →
    ∀ be : G → ZMod r, IsOpenKernelCharOn r N be → ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
    ∃ (M H' : Subgroup G'), IsOpenNormalSubgroup M ∧ M ≤ H' ∧ IsOpenNormalSubgroup H' ∧ ¬ r ∣ H'.index ∧
      ∃ (d₁ d₂ : ℕ) (ρ₁ : H' →* GL (Fin d₁) ℂ) (ρ₂ : H' →* GL (Fin d₂) ℂ),
        (∀ y : H', (y : G') ∈ M → ρ₁ y = 1 ∧ ρ₂ y = 1) ∧
        ∀ (y : H') (x : G), IsProRElement r (y : G') → ((y : G'), x) ∈ D.CC →
          (ρ₁ y : Matrix (Fin d₁) (Fin d₁) ℂ).trace - (ρ₂ y : Matrix (Fin d₂) (Fin d₂) ℂ).trace =
            ∑ᶠ ga : G ⧸ N, ζ ^ (be (ga.out * x * ga.out⁻¹)).val

end G
end PadicSections
