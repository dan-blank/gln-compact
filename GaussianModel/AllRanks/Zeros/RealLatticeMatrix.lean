import Mathlib

noncomputable section
namespace Grand.Zero
open MeasureTheory Matrix Filter Topology Set
open scoped ENNReal
variable {n : ℕ}

variable (n) in
abbrev Mat := Fin n → Fin n → ℝ

def covol (g : Mat n) : ℝ := |(of g).det|

theorem covol_nonneg (g : Mat n) : 0 ≤ covol g := abs_nonneg _

@[fun_prop] theorem continuous_covol : Continuous (covol (n := n)) := (continuous_id.matrix_det).abs

end Grand.Zero
