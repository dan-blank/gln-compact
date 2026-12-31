import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.Basic
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Points
open Filter Topology
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def lower (x : ℚ_[p] × ℚ_[p]) : SL(3, ℚ_[p]) := ⟨!![1, 0, 0; x.1, 1, 0; x.2, 0, 1], by simp [Matrix.det_fin_three]⟩
def upper (y : ℚ_[p] × ℚ_[p]) : SL(3, ℚ_[p]) := ⟨!![1, y.1, y.2; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

theorem val_lower (x) : (lower (p := p) x).1 = !![1, 0, 0; x.1, 1, 0; x.2, 0, 1] := rfl
theorem val_upper (y) : (upper (p := p) y).1 = !![1, y.1, y.2; 0, 1, 0; 0, 0, 1] := rfl

theorem lower_add (x y) : lower (p := p) (x + y) = lower x * lower y := Subtype.ext (by simp [val_lower])
theorem upper_add (x y) : upper (p := p) (x + y) = upper x * upper y := Subtype.ext (by simp [val_upper, add_comm])
@[simp] theorem lower_zero : lower (p := p) 0 = 1 := by simpa using lower_add (p := p) 0 0
@[simp] theorem upper_zero : upper (p := p) 0 = 1 := by simpa using upper_add (p := p) 0 0
@[fun_prop] theorem continuous_lower : Continuous (lower (p := p)) := Continuous.subtype_mk (by fun_prop) _
@[fun_prop] theorem continuous_upper : Continuous (upper (p := p)) := Continuous.subtype_mk (by fun_prop) _

variable {J : Set SL(3, ℚ_[p])}

@[fun_prop] theorem continuous_entry (i j) : Continuous fun w : SL(3, ℚ_[p]) => w.1 i j := continuous_subtype_val.matrix_elem i j

end SteinbergRankThree.Gauss.Count.Points
