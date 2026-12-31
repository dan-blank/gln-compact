import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open scoped ENNReal

open Real
open ENNReal (ofReal)

noncomputable def geometricProb (t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (1 - ofReal (exp (-t))) * ofReal (exp (-t)) ^ n

variable {σ : Type*} [Fintype σ] {w k : σ → ℝ} (hw : ∀ v, 0 < w v)
include hw
