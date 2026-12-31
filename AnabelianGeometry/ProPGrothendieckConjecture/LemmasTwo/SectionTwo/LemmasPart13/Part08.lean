import Mathlib

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
variable {p : ℕ} [Fact p.Prime]
def isAdditiveSmallNearOne (k : ℤ_[p] → ℤ_[p]) : Prop := (∀ x ≠ 0, ∀ y ≠ 0, k (x * y) = k x + k y) ∧ ∀ m : ℕ, ∃ N : ℕ, ∀ x, (p : ℤ_[p]) ^ N ∣ x → (p : ℤ_[p]) ^ m ∣ k (1 + x)
variable {k : ℤ_[p] → ℤ_[p]} (H : isAdditiveSmallNearOne k)
include H
end ProPGrothendieck.MotivicMarkedExtensions.G
