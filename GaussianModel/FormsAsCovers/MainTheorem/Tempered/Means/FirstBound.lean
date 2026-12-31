import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs

namespace FormsAsCovers.Summit.Tempered.Mean

open Infinity Matrix MeasureTheory Finset
open Tail (xi spread wedgeNorm)

variable {k : ℕ} {l t B : ℝ}

theorem unip_apply (w : Fin (k + 1) → ℂ) (i j) : unip w i j = (if i = j then 1 else 0) + if i = 0 then (Fin.cons 0 w : Fin _ → ℂ) j else 0 := by
  simp [unip, Matrix.one_apply, vecMulVec_apply, Pi.single_apply]

@[simp] theorem unip_zero : unip (0 : Fin (k + 1) → ℂ) = 1 := by ext i j; cases j using Fin.cases <;> simp [unip_apply, Matrix.one_apply]

@[simp] theorem det_unip (w : Fin (k + 1) → ℂ) : (unip w).det = 1 := by
  rw [unip, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp

end FormsAsCovers.Summit.Tempered.Mean
