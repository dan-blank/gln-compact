import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Mean
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace SteinbergRankThree.Separation
open Filter Topology MeasureTheory Metric

variable [Datum] {N : ℕ} {u f : Addr}

def reMul : RealAddress →L[ℝ] RealAddress →L[ℝ] RealAddress := LinearMap.toContinuousLinearMap
  { toFun v := reLeft (re v)
    map_add' _ _ := ContinuousLinearMap.ext fun w => (reRight (re w)).map_add ..
    map_smul' _ _ := ContinuousLinearMap.ext fun w => (reRight (re w)).map_smul .. }

@[simp] theorem re_reMul (v w) : re (reMul v w) = re v * re w := re_reLeft ..
end SteinbergRankThree.Separation
