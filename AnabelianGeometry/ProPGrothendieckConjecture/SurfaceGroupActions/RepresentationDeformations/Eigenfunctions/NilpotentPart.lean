import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Uniqueness

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace ProPGrothendieck.SenTheoryCharts
variable {p : ℕ} [Fact p.Prime]
theorem norm_mul_intCast_le_inv_prime (k : ℤ) {z : ℂ_[p]} (hz : ‖z‖ ≤ (p : ℝ)⁻¹) : ‖z * k‖ ≤ (p : ℝ)⁻¹ := by
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ k)).trans hz
theorem padic_exp_mul_intCast (hp : p ≠ 2) (k : ℤ) {z : ℂ_[p]} (hz : ‖z‖ ≤ (p : ℝ)⁻¹) : exp (z * k) = exp z ^ k := by
  have z0 := (exp_unit ex_holds₂ hp (by simp) hz).ne_zero
  have a : ∀ j : ℤ, exp (z * (j + 1 : ℤ)) = exp (z * j) * exp z := fun j => by
    rw [← ((ex_holds₂ p ℂ_[p] hp (by simp)).1 _ _ (norm_mul_intCast_le_inv_prime j hz) hz).2.2 (Commute.all _ _)]; push_cast; rw [mul_add_one]
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih => rw [a, ih, zpow_add_one₀ z0]
  | pred j ih => rw [zpow_sub_one₀ z0, ← ih, eq_mul_inv_iff_mul_eq₀ z0, ← a, sub_add_cancel]
variable {X : Fr p} {n : Type} [Fintype n]
end ProPGrothendieck.SurfaceGroupOuterActions.C
