import ForMathlib.Analysis.Integral.Tonelli
import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Real Function
open ENNReal (ofReal)
open scoped ENNReal

noncomputable section

namespace JetCount

variable (p : ℕ) {m : ℕ} (β : ℝ)

def higherWeight (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ (j + 1 : ℕ) * α j

def levelRate (j : Fin m) : ℝ := (j + 1) * (β * p ^ (j + 1 : ℕ))

abbrev gibbsProb (α : Fin m → ℕ) : ℝ≥0∞ := ∏ j, geometricProb (levelRate p β j) (α j)

variable (m) in
def gibbsMean (f : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' α : Fin m → ℕ, gibbsProb p β α * f (higherWeight p α)

variable {p β} {f g : ℕ → ℝ≥0∞}

variable (hp : 2 ≤ p) (hβ : 0 < β)
include hp hβ

end JetCount
