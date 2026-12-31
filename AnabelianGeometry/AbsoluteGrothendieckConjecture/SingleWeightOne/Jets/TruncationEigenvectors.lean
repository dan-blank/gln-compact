import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.GenericStep
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Truncations
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.TaylorIdentity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries
  Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ {g : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : ∀ I, ‖coeff I f‖ ≤ 1) : f ∈ tateAlgebraEqualRadius ℂ_[p] g r := by
  show MvPowerSeries.IsRestricted _ _
  have ht := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.radPow_tendsto (g := g) (rh := fun _ => r) (fun _ => ⟨hr0, hr1⟩)
  refine squeeze_zero (fun t => mul_nonneg (norm_nonneg _) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂
    (fun _ => hr0) t).le) (fun t => ?_) ht
  calc ‖coeff t f‖ * t.prod (fun i e => (fun _ : Fin g => r) i ^ e)
      ≤ 1 * t.prod (fun i e => (fun _ : Fin g => r) i ^ e) :=
        mul_le_mul_of_nonneg_right (hf t) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂ (fun _ => hr0) t).le
    _ = _ := one_mul _

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
