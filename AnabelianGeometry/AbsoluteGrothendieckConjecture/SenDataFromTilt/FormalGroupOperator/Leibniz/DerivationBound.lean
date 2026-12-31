import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MultiplicativeFormalGroup.Basic

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem lb_prod (r : ℝ) (t : Fin 1 →₀ ℕ) :
    t.prod (fun (_ : Fin 1) (k : ℕ) => r ^ k) = r ^ (t 0) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero r), Fin.prod_univ_one]

theorem lb_log_mem {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := by
  have hinj : Function.Injective (fun t : Fin 1 →₀ ℕ => t 0) := fun s t h => by
    rw [finOne_eq_single s, finOne_eq_single t]
    exact congrArg (Finsupp.single 0) h
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) * r ^ n) Filter.cofinite (nhds 0) := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  show Filter.Tendsto (fun t : Fin 1 →₀ ℕ => ‖coeff t (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])‖ *
    t.prod (fun _ k => r ^ k)) Filter.cofinite (nhds 0)
  refine squeeze_zero (fun t => ?_) (fun t => ?_) (hlim.comp hinj.tendsto_cofinite)
  · rw [lb_prod]
    positivity
  · rw [lb_prod, Function.comp_apply]
    exact mul_le_mul_of_nonneg_right (mulFormalLog_coeff_norm padicComplex_norm_prime₄ t) (pow_nonneg hr0 _)

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
