import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.ClassCoboundary
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Persistence.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Persistence.VanishingClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.ScalingLemmas
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.LimitForm.Defs


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx Pt)
open AbsoluteGrothendieck.L0 (Eqv)
open AbsoluteGrothendieck.LevelTower (Yy.gaussField_theta_mem₂ Yy.io_mem_gaussField top_eqv_symm top_eqv_trans)
variable {p : ℕ} [Fact p.Prime]

theorem sectionBlock_deck_fixes_beta {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X} (z : Pt M) (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a := by
  simp only [Pt.β, map_sum, map_mul, σ.2.2 _ (Yy.gaussField_theta_mem₂ _ _), σ.2.2 _ (Yy.io_mem_gaussField _ _)]

theorem eqv_beta_map₂ {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X} (z : Pt M) (σ : z.G.De) {x x' : z.G.CC} (h : Eqv z.β x x') :
    Eqv z.β (σ.1 x) (σ.1 x') := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, by rw [map_add, sectionBlock_deck_fixes_beta]⟩

def ppS {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X} (z : Pt M) (x : z.G.CC) : Subgroup z.G.De where
  carrier := {σ | Eqv z.β x (σ.1 x)}
  one_mem' := ⟨0, by
    have h0 : z.β 0 = 0 := by simpa using top_beta_add z 0 0
    rw [h0, add_zero]; rfl⟩
  mul_mem' := fun {σ τ} h1 h2 => top_eqv_trans (top_beta_add z) h1 (eqv_beta_map₂ z σ h2)
  inv_mem' := fun {σ} h => by
    have h1 := eqv_beta_map₂ z σ⁻¹ h
    have e : (σ⁻¹).1 (σ.1 x) = x := σ.1.symm_apply_apply x
    rw [e] at h1
    exact top_eqv_symm (top_beta_add z) h1

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
