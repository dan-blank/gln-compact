import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.BackAndForth.GradedEquivalence

namespace PadicSections
namespace G
namespace LargeExtensionBound

open GradedDefinability

variable {O : Type}

def BigOn (Iso : (ℕ → O) → (ℕ → O) → Prop) (sz : O → ℕ) (Ext : O → O → Prop) (n : ℕ) : Prop :=
  ∀ (o : ℕ → O), (∀ i, sz (o i) = n) → ∀ (X Y : ℕ → Set O),
    (∀ i, X i ⊆ {x | Ext (o i) x} ∧ Y i ⊆ {x | Ext (o i) x} ∧
      ((i + 1 : ℕ) : ℕ∞) ≤ (X i).encard ∧ ((i + 1 : ℕ) : ℕ∞) ≤ (Y i).encard) →
    ∃ x y : ℕ → O, (∀ i, x i ∈ X i ∧ y i ∈ Y i) ∧ Iso x y

end LargeExtensionBound
end G
end PadicSections
