import Mathlib
import ForMathlib.Compatibility.Lemmas

namespace ArtinSoluble.C.Hadamard
open Finset

variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem norm_det_le (A : Matrix ι ι K) (B : ι → ℝ) (h : ∀ i j, ‖A i j‖ ≤ B i) :
    ‖A.det‖ ≤ ∏ i, B i := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (prod_nonneg fun i _ => (norm_nonneg _).trans (h i i)) fun σ _ => ?_
  rw [norm_units_zsmul, norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _

end ArtinSoluble.C.Hadamard
