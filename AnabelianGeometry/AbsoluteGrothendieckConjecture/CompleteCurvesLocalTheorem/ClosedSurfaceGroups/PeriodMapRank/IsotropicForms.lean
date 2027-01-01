import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.WeightOneKernel
import AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Pairs.TwistedInvariants

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.SecondMomentDistributions.MM Filter Topology
open AbsoluteGrothendieck.TransportRankOne.Cof (pow_dvd_iff_toZModPow_eq_zero₃ restrict_mem_weightHom_of_le)
noncomputable section
open AbsoluteGrothendieck.L0 (form)
variable {p : ℕ} [Fact p.Prime]

theorem symplectic_form_eq_sum_form_mul_sub {F : Type} [Group F] {V : Subgroup F} {g h : ℕ} (a b : Fin g → V) (f : F → Fin h → ℤ_[p])
    (c c' : Fin h → ℂ_[p]) : ∑ i, ∑ l, c i * c' l * GaussFieldAbelConverse.zc p (AbsoluteGrothendieck.SecondMomentModules.om p a b (fun y => f y i) fun y => f y l) =
      ∑ n, (form c (f (a n)) * form c' (f (b n)) - form c (f (b n)) * form c' (f (a n))) := by
  simp only [AbsoluteGrothendieck.SecondMomentModules.om, form, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => Finset.sum_comm) (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [map_sub, map_mul]
  ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
