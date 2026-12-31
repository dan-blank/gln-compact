import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.CocyclePushforward
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.LogarithmOfFactor
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.Convergence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.NormBounds.MagnusHomomorphismBound
namespace AbsoluteGrothendieck.DeterminantFactorization.TorsionCocycles
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem to_log_cont : ContinuousOn (padicLogSeries p) {u | ‖u - 1‖ < 1} := by
  intro u0 h0
  have hp : (0 : ℝ) < (p : ℝ) ^ (-2 : ℤ) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min ε ((p : ℝ) ^ (-2 : ℤ)), lt_min hε hp, fun u hu hd => ?_⟩
  have n0 := ne_zero_of_norm_sub_one_lt_one h0
  have e : ‖u * u0⁻¹ - 1‖ = ‖u - u0‖ := by
    rw [show u * u0⁻¹ - 1 = (u - u0) * u0⁻¹ by field_simp, norm_mul, norm_inv, norm_eq_one_of_norm_sub_one_lt_one₄ h0, inv_one, mul_one]
  rw [dist_eq_norm] at hd ⊢
  have := LogMul_thm (p := p) u u0⁻¹ hu (norm_inv_sub_one_lt_one h0)
  rw [rankOneLine_log_inv h0, ← sub_eq_add_neg] at this
  rw [← this, LogNorm_thm (p := p) _ (e ▸ (hd.trans_le (min_le_right _ _)).le), e]
  exact hd.trans_le (min_le_left _ _)

end
end AbsoluteGrothendieck.DeterminantFactorization.TorsionCocycles
