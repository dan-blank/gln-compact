import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

noncomputable section

namespace SteinbergRankThree.Orbits

open Filter Topology Real
open scoped MatrixGroups

def horo (x : ℝ × ℝ) : SL(3, ℝ) := ⟨!![1, x.1, x.2; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

def push (t : ℝ) : SL(3, ℝ) := ⟨!![(exp t ^ 2)⁻¹, 0, 0; 0, exp t, 0; 0, 0, exp t], by simp [Matrix.det_fin_three]; field_simp⟩

def corner (b : SL(3, ℝ)) : ℝ × ℝ := (b.1 0 1, b.1 0 2)

@[simp] theorem corner_horo (x) : corner (horo x) = x := rfl

@[fun_prop] theorem continuous_entry (i j) : Continuous fun b : SL(3, ℝ) => b.1 i j := continuous_subtype_val.matrix_elem i j
@[fun_prop] theorem continuous_corner : Continuous corner := (continuous_entry ..).prodMk (continuous_entry ..)

theorem horo_add (x y) : horo (x + y) = horo x * horo y := Subtype.ext <| by
  rw [Matrix.SpecialLinearGroup.coe_mul]; simp [horo, add_comm]

@[simp] theorem horo_zero : horo 0 = 1 := by simpa using horo_add 0 0
end SteinbergRankThree.Orbits
