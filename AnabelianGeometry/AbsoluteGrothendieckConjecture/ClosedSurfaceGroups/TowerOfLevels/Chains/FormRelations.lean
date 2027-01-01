import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.TowerStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.DenseGenerators

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Dc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx)
variable {p : ℕ} [Fact p.Prime]

theorem exists_ab_eq_lattice_element {X : Ctx p} (M : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod X) (a : M.B) : ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (exists_pair_foxDerivationMatrix M)
  exact hP.2.2.2.1 a

theorem isHom_mod_ab_apply {X : Ctx p} (M : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod X) (i : Fin M.h) : IsHom p M.V fun y => M.ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (exists_pair_foxDerivationMatrix M)
  exact hP.2.2.1 i

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Dc
