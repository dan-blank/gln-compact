import Mathlib
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Multiplicative
section
variable (p : ℕ) [Fact p.Prime]
abbrev Qb : Type := PadicAlgCl p
abbrev G0 : Type := Qb p ≃ₐ[ℚ_[p]] Qb p
def PadicInertiaSubgroup₂ : Subgroup (G0 p) := fixingSubgroup _ {z : Qb p | ∃ n, ¬ p ∣ n ∧ z ^ n = 1}
def WildInertia₂ : Subgroup (G0 p) := fixingSubgroup _ {z : Qb p | ∃ n, ¬ p ∣ n ∧ z ^ n = p}
def RootsOfUnityFixer (n : ℕ) : Subgroup (G0 p) := fixingSubgroup _ {z : Qb p | z ^ n = 1}
def CyclotomicCharacterKernel : Subgroup (G0 p) := ⨅ n, RootsOfUnityFixer p (p ^ n)
variable {p} (G D : Subgroup (G0 p))
variable {E : Type} [Group E] [TopologicalSpace E] (q : E →* G0 p)
variable (H : Subgroup (G0 p × G0 p))
variable {G} {l : ℕ} [NeZero l] (θ : G →* Multiplicative (ZMod l)) (κ : G → ZMod l → ℤ_[p])
variable {S : Type} [Fintype S] (Γ : Subgroup E) (κ : S → ℕ → E → (Qb p)ˣ)
end
def A0 (T : ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime], T p
def L1 : Prop := A0 fun p _ => (∀ g, g ∈ PadicInertiaSubgroup₂ p ↔ ∀ z, ‖z‖ ≤ 1 → ‖g z - z‖ < 1) ∧ (∀ z : Qb p, ‖z‖ = 1 → ∃! ζ, (∃ n, ¬ p ∣ n ∧ ζ ^ n = 1) ∧ ‖z - ζ‖ < 1) ∧
  (∀ g, g ∈ WildInertia₂ p ↔ ∀ z ≠ 0, ‖g z - z‖ < ‖z‖) ∧ WildInertia₂ p ≤ PadicInertiaSubgroup₂ p ⊓ RootsOfUnityFixer p p ∧ ∀ H ∈ ({PadicInertiaSubgroup₂ p, WildInertia₂ p, CyclotomicCharacterKernel p} : Set _) ∪ Set.range (RootsOfUnityFixer p), H.Normal ∧ IsClosed (H : Set (G0 p))
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
