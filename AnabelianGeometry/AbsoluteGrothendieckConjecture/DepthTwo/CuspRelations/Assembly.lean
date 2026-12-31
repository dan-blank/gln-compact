import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem tendsto_prime_rpow_sub_nat_zero (C : ℝ) :
    Tendsto (fun k : ℕ => (p : ℝ) ^ (C - (k : ℝ))) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h : (fun k : ℕ => (p : ℝ) ^ (C - (k : ℝ))) = fun k : ℕ => (p : ℝ) ^ C / (p : ℝ) ^ k := by
    funext k
    rw [Real.rpow_sub hp0, Real.rpow_natCast]
  rw [h]
  exact Tendsto.div_atTop tendsto_const_nhds (tendsto_pow_atTop_atTop_of_one_lt hp1)

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
