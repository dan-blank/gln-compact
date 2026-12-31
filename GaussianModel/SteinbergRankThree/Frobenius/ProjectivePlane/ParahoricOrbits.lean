import GaussianModel.SteinbergRankThree.Frobenius.ProjectivePlane.Basic

namespace SteinbergRankThree.Frobenius.Unif
open Finset Matrix IsUltrametricDist
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {w : ϖ.group → ℝ} {g : ϖ.group} {x y z : ℚ_[p]}

variable (ϖ) in
def point (y z : ℚ_[p]) : ϖ.group := ϖ.special !![1, y, z; 0, 1, 0; 0, 0, 1]

abbrev InBall (g : ϖ.group) : Prop := ‖g.1.1 0 1‖ < ‖g.1.1 0 0‖ ∧ ‖g.1.1 0 2‖ < ‖g.1.1 0 0‖

theorem of_not_inBall (h : ¬ InBall g) : g.1.1 0 1 ≠ 0 ∧ ‖g.1.1 0 0‖ ≤ ‖g.1.1 0 1‖ ∧ ‖g.1.1 0 2‖ ≤ ‖g.1.1 0 1‖ ∨
    g.1.1 0 2 ≠ 0 ∧ ‖g.1.1 0 0‖ ≤ ‖g.1.1 0 2‖ ∧ ‖g.1.1 0 1‖ ≤ ‖g.1.1 0 2‖ := by
  have : ¬ (‖g.1.1 0 0‖ ≤ 0 ∧ ‖g.1.1 0 1‖ ≤ 0 ∧ ‖g.1.1 0 2‖ ≤ 0) := fun k => g.1.det.ne_zero <| by
    simp only [norm_le_zero_iff] at k; simp [det_fin_three, k]
  simp only [← norm_pos_iff]
  unfold InBall at h
  grind

end
end SteinbergRankThree.Frobenius.Unif
