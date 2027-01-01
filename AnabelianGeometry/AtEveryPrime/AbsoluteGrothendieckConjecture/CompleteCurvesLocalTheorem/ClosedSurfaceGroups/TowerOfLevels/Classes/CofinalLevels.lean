import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.CofinalLevels
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.GaussPointClasses



namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Cof
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def isLevelChain₂AtEveryPrime (X : CtxAtEveryPrime p) (M : ℕ → ModAtEveryPrime X) (k : ℕ → ℕ) : Prop :=
  ∀ j, (M j).IsFull ∧ (∃ z : PtAtEveryPrime (M j), z.Level) ∧ 1 ≤ k j ∧ (M j).IsModPowerKernel (k j) (M (j + 1)).V

theorem isLevelChain_antitone_atEveryPrime {X : CtxAtEveryPrime p} {M : ℕ → ModAtEveryPrime X} {k : ℕ → ℕ} (hM : isLevelChain₂AtEveryPrime p X M k) (j m : ℕ) :
    (M (j + m)).V ≤ (M j).V := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact fun v hv => ih (((hM (j + m)).2.2.2 v).1 hv).1

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Cof
