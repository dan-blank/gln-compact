import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.MultiplicityStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.CuspConjugacy
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.OpenSubgroupForms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty

namespace AbsoluteGrothendieck.W80.Ind
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem continuous_zc_embedding : Continuous (GaussFieldAbelConverse.zc p) := by
  have h : (GaussFieldAbelConverse.zc p : ℤ_[p] → ℂ_[p]) = (rankOneBaseCp p).ι := funext fun a => (GaussFieldAbelConverse.Ch.rankOneBaseCp_iota a).symm
  rw [h]
  exact (rankOneBaseCp p).ι_cont

theorem ind_lin (f : ℤ_[p] →+ ℂ_[p]) (hf : Continuous f) (u : ℤ_[p]) : f u = GaussFieldAbelConverse.zc p u * f 1 := by
  refine PadicInt.denseRange_intCast.induction_on u
    (isClosed_eq hf (continuous_zc_embedding.mul continuous_const)) fun m => ?_
  rw [map_intCast (GaussFieldAbelConverse.zc p), ← zsmul_eq_mul, ← map_zsmul, zsmul_one]

end
end AbsoluteGrothendieck.W80.Ind
