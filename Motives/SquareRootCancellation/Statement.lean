import Mathlib

noncomputable section
namespace Motives.Statement
open NumberField Filter

abbrev AbsoluteGaloisGroupOfRationals := Gal(AlgebraicClosure ℚ/ℚ)

def IsFrobenius (p : ℕ) (σ : AbsoluteGaloisGroupOfRationals) : Prop :=
  ∃ P : Ideal (𝓞 (AlgebraicClosure ℚ)), P.IsPrime ∧ ↑p ∈ P ∧ ∀ x, σ • x - x ^ p ∈ P

def IsInertia (p : ℕ) (σ : AbsoluteGaloisGroupOfRationals) : Prop :=
  ∃ P : Ideal (𝓞 (AlgebraicClosure ℚ)), P.IsPrime ∧ ↑p ∈ P ∧ ∀ x, σ • x - x ∈ P

variable {V : Type} [AddCommGroup V] [Module ℚ_[2] V]

def Cancels (a : ℕ → ℤ) (θ γ : ℝ) : Prop :=
  ∃ C : ℕ,
    (fun x : ℝ => (∑ p ∈ Nat.primesLE ⌊x⌋₊, a p * Real.log p) - γ * x ^ (⌊θ⌋₊ + 1) / (⌊θ⌋₊ + 1))
      =O[atTop] fun x : ℝ => x ^ (θ + 1 / 2) * Real.log x ^ C

end Motives.Statement
