import Mathlib

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def padicLogSeries (u : ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, (-1 : ℂ_[p]) ^ k * (u - 1) ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p])

def padicLogNormEq : Prop :=
  ∀ u : ℂ_[p], ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) → ‖padicLogSeries p u‖ = ‖u - 1‖

def padicLogMul : Prop :=
  ∀ u v : ℂ_[p], ‖u - 1‖ < 1 → ‖v - 1‖ < 1 → padicLogSeries p (u * v) = padicLogSeries p u + padicLogSeries p v

example : NormedSpace ℚ_[p] (ℚ_[p] × ℂ_[p]) := inferInstance

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
