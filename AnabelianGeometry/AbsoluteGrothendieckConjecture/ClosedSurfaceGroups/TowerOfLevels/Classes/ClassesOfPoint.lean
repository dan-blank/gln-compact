import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.TowerStatements


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.W71.Ch
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology PowerSeries Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx)
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod X}

theorem three_le_prime₂ (X : Ctx p) : 3 ≤ p := by
  have h1 := X.hyp.1.1
  have h2 := (Fact.out : p.Prime).two_le
  omega

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.W71.Ch
