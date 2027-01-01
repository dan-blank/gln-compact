import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.TowerStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Chains.FormRelations

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Nl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Dc
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Arith Ctx)
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

theorem ab_mul_eq_add (M : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod X) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w) = M.ab v + M.ab w :=
  funext fun i => (Dc.isHom_mod_ab_apply M i).2 v hv w hw

theorem ab_one_eq_zero₃ (M : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod X) : M.ab 1 = 0 := by
  have := ab_mul_eq_add M (one_mem _) (one_mem _)
  rw [mul_one] at this
  exact left_eq_add.1 this

theorem ab_conj_eq (M : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod X) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w * v⁻¹) = M.ab w := by
  have h1 := ab_mul_eq_add M hv (inv_mem hv)
  rw [mul_inv_cancel, ab_one_eq_zero₃] at h1
  rw [ab_mul_eq_add M (mul_mem hv hw) (inv_mem hv), ab_mul_eq_add M hv hw, add_right_comm (M.ab v), ← h1, zero_add]

variable (S : Sc A)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Nl
