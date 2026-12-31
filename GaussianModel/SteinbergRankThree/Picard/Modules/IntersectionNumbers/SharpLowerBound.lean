import Mathlib

namespace SteinbergRankThree.Picard.Modules.Numbers

def Deep (d a b : ℕ) : Prop := d * a ≤ (d + 1) * b ∧ d * b ≤ (d + 1) * a

noncomputable def square (q a b : ℝ) : ℝ := ((a + b) / 2) ^ 2 + (a - b) ^ 2 * q

def IsCount (d : ℕ) (q : ℝ) (F : ℕ → ℕ → ℝ) : Prop := ∃ c₀ c₁ c₂ σ : ℝ, ∀ a b, Deep d a b → F a b = c₀ + c₁ * a + c₂ * b + σ * square q a b

variable {d a b : ℕ} {q : ℝ} {F : ℕ → ℕ → ℝ}

theorem Deep.symm (h : Deep d a b) : Deep d b a := And.symm h

end SteinbergRankThree.Picard.Modules.Numbers
