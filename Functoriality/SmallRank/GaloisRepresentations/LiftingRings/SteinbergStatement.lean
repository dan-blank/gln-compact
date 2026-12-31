import Mathlib

namespace ResidualImage
open Polynomial

noncomputable def wtSpace {V : Type} [AddCommGroup V] [Module ℂ V] (q : ℕ) (Φ : Module.End ℂ V)
    (j : ℝ) : Submodule ℂ V :=
  ⨆ (μ : ℂ) (_ : ‖μ‖ ^ 2 = (q : ℝ) ^ j), Φ.maxGenEigenspace μ

def IsPure {V : Type} [AddCommGroup V] [Module ℂ V] (q : ℕ) (Φ N : Module.End ℂ V) (w : ℝ) : Prop :=
  (∀ μ, Φ.HasEigenvalue μ → ∃ i : ℤ, ‖μ‖ ^ 2 = (q : ℝ) ^ (w + i)) ∧
    ∀ i : ℕ, Set.BijOn (N ^ i) (wtSpace q Φ (w + i)) (wtSpace q Φ (w - i))

end ResidualImage
