import GaussianModel.SteinbergRankThree.Separation.Rigidity.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Center
import Mathlib.Tactic.Module

namespace SteinbergRankThree.Separation.Rigid
open Filter Topology Matrix
open scoped MatrixGroups

abbrev Vec := Fin 3 → ℝ

def Close (δ : ℝ) (F : Vec → Vec) : Prop := ∀ w, ‖F w - w‖ ≤ δ * ‖w‖

variable {K L δ : ℝ} {g : SL(3, ℝ)} {F : Vec → Vec}

theorem Close.mono (h : Close K F) (k : K ≤ L) : Close L F := fun w => (h w).trans (by gcongr)

theorem Close.le (h : Close δ F) (w) : ‖F w‖ ≤ (1 + δ) * ‖w‖ := by linarith [h w, norm_sub_norm_le (F w) w]

theorem Close.ge (h : Close δ F) (w) : (1 - δ) * ‖w‖ ≤ ‖F w‖ := by linarith [h w, norm_sub_norm_le w (F w), norm_sub_rev w (F w)]

theorem Close.ne_zero (h : Close δ F) (k : δ < 1) {w} (hw : w ≠ 0) : F w ≠ 0 :=
  norm_pos_iff.1 ((mul_pos (sub_pos.2 k) (norm_pos_iff.2 hw)).trans_le (h.ge w))

end SteinbergRankThree.Separation.Rigid
