import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace IdempotentCornerMaps

open TruncatedWittModel

def FFa {Sg : Type} {M : ℕ → Type} [∀ κ, Monoid (M κ)] (ph : ∀ κ, List Sg → M κ) (Sl : Set Sg)
    (g : ∀ κ, M κ) : Prop :=
  ∀ κ₀, ∃ u : List Sg, u ≠ [] ∧ (∀ d ∈ u, d ∈ Sl) ∧ ∀ κ ≤ κ₀, g κ = ph κ u

def FiniteMonoidFamilyStatement : Prop :=
  ∀ (Sg : Type) (M : ℕ → Type) [∀ κ, Monoid (M κ)] [∀ κ, Finite (M κ)] (ph : ∀ κ, List Sg → M κ),
    (∀ κ u v, ph κ (u ++ v) = ph κ v * ph κ u) → ∀ Sl : Set Sg,
    (∀ u : List Sg, u ≠ [] → (∀ d ∈ u, d ∈ Sl) → FFa ph Sl (fun κ => ph κ u)) ∧
    (∀ g g', FFa ph Sl g → FFa ph Sl g' → FFa ph Sl (fun κ => g κ * g' κ)) ∧
    (∀ s : ℕ → ∀ κ, M κ, (∀ n, FFa ph Sl (s n)) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g, FFa ph Sl g ∧
      ∀ κ, ∀ᶠ n in Filter.atTop, s (φ n) κ = g κ) ∧
    ∀ g, FFa ph Sl g → ∃ e, FFa ph Sl e ∧ (∀ κ, e κ * e κ = e κ) ∧
      ∀ κ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → e κ = g κ ^ (Nat.factorial N)

end IdempotentCornerMaps
end G
end PadicSections
