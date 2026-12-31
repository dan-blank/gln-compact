import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange

namespace FormsAsCovers.Language
open Filter Topology Finset

variable {r : ℕ} {p : ℚ≥0 → ℝ}

def polys (r : ℕ) : Submodule ℝ (ℚ≥0 → ℝ) where
  carrier := {p | ∀ a, (fwdDiff a)^[r + 1] p = 0}
  zero_mem' a := Function.iterate_fixed (by ext; simp [fwdDiff]) _
  add_mem' h k a := by rw [fwdDiff_iter_add, h a, k a, add_zero]
  smul_mem' c _ h a := by rw [fwdDiff_iter_const_smul, h a, smul_zero]

end FormsAsCovers.Language
