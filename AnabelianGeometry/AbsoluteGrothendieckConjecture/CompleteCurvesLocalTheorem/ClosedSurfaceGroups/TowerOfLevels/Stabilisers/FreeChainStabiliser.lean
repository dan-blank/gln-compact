import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.ScalingLemmas

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx Mod Pt)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Arith)
open AbsoluteGrothendieck.L0 (Eqv)
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

theorem sectionBlock_beta_zero {M : Mod X} (z : Pt M) : z.β 0 = 0 := by
  have h := top_beta_add z 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem eqv_one_apply₂ {M : Mod X} (z : Pt M) (x : z.G.CC) : Eqv z.β x ((1 : z.G.De).1 x) :=
  ⟨0, by rw [sectionBlock_beta_zero, add_zero]; rfl⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cn
