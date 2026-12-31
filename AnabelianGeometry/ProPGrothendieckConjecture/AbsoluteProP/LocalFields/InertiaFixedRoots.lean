import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Inertia

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_pow_sub_one_and_geom_sum_le {w : Qb p} (h : ‖w - 1‖ ≤ 1) (k : ℕ) : ‖w ^ k - 1‖ ≤ ‖w - 1‖ ∧ ‖∑ i ∈ Finset.range k, w ^ i - k‖ ≤ ‖w - 1‖ := by
  have a : ∀ {x y : Qb p} {c}, ‖x‖ ≤ c → ‖y‖ ≤ c → ‖x + y‖ ≤ c := fun u v => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u v)
  induction k with
  | zero => simp
  | succ k i =>
    refine ⟨?_, by rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]; exact a i.2 i.1⟩
    rw [show w ^ (k + 1) - 1 = (w - 1) * (w ^ k - 1) + (w ^ k - 1 + (w - 1)) by ring]
    exact a ((norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (i.1.trans h))) (a i.1 le_rfl)
theorem norm_natCast_p_lt_one : ‖(p : Qb p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
