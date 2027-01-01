import GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finsupp.Weight

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Finset IsUltrametricDist

variable [Datum] {x : ℕ → Cl} {k : ℕ} {B W : ℝ≥0} {a b : Cl}

theorem nnnorm_eq_of_sub_lt (h : ‖a - b‖₊ < ‖b‖₊) : ‖a‖₊ = ‖b‖₊ := by
  simpa [h.le] using nnnorm_add_eq_max_of_nnnorm_ne_nnnorm h.ne

end SteinbergRankThree.Half
