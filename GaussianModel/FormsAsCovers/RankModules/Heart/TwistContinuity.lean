import GaussianModel.FormsAsCovers.RankModules.Heart.Koszul
import GaussianModel.FormsAsCovers.ShearedStability.Slopes
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.FieldDivision
import GaussianModel.Ramanujan.Stability.Rigidity

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing FormsAsCovers.Shear

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D]

theorem abs_step_le {N : ℕ} (p : 0 < N) (d : ℕ) {u : ℕ → ℝ} {m : ℝ} (z : (fwdDiff 1)^[d] u = 0) (b : ∀ k ≤ d * N, |u k| ≤ m) :
    |N * (u 1 - u 0)| ≤ 2 * (2 ^ d - 1) * m := by
  induction d generalizing u m with
  | zero => simp [show u = 0 from z]
  | succ d ih =>
    let A (u : ℕ → ℝ) (k : ℕ) : ℝ := u k - (∑ i ∈ .range N, u (k + i)) / N
    have c : Function.Commute (fwdDiff 1) A := fun u => by
      ext k; simp only [A, fwdDiff, Finset.sum_sub_distrib, add_right_comm k 1]; ring
    rw [Function.iterate_succ_apply'] at z
    have const k : (fwdDiff 1)^[d] u k = (fwdDiff 1)^[d] u 0 := by
      induction k with
      | zero => rfl
      | succ k h => exact (sub_eq_zero.1 (congrFun z k)).trans h
    have h := ih (u := A u) (m := m + m) (by rw [c.iterate_left d u]; ext k; simp only [A]; rw [funext const]; simp [p.ne']) fun k l => by
      refine (abs_sub _ _).trans (add_le_add (b k (by nlinarith)) ?_)
      grw [abs_div, Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun i h => b (k + i) (by nlinarith [Finset.mem_range.1 h])]
      simp [p.ne']
    have e : N * (A u 1 - A u 0) = N * (u 1 - u 0) - (u N - u 0) := by
      rw [← Finset.sum_range_sub u N]; simp only [A, Finset.sum_sub_distrib, zero_add, add_comm 1]; field_simp; ring
    have x := b N (by nlinarith); have y := b 0 (by simp)
    rw [e] at h; rw [abs_le] at *; rw [pow_succ]; constructor <;> linarith [h.1, h.2, x.1, x.2, y.1, y.2]

end FormsAsCovers.Labels
