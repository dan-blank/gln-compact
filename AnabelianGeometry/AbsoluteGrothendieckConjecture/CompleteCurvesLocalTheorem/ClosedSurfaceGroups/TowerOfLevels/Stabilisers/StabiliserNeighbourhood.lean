import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Stabilisers.FreeChainStabiliser

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx Pt)
open AbsoluteGrothendieck.LevelTower.Cn (fix_io fix_θ)
open Classical
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X} (z : Pt M)

theorem deck_apply_beta_eq_beta (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a := by
  simp only [Pt.β, map_sum, map_mul, fix_io, fix_θ]

theorem pow_apply_eq_add_beta_nsmul₂ (x : z.G.CC) (σ : z.G.De) (a : M.B) (h : σ.1 x = x + z.β a) (d : ℕ) :
    (σ ^ d).1 x = x + z.β (d • a) := by
  induction d with
  | zero => rw [pow_zero, zero_smul, sectionBlock_beta_zero, add_zero]; rfl
  | succ d ih =>
    have e : (σ ^ (d + 1)).1 x = σ.1 ((σ ^ d).1 x) := by rw [pow_succ']; rfl
    rw [e, ih, map_add, h, deck_apply_beta_eq_beta, succ_nsmul, top_beta_add]; ring

def HasTwoClassTranslationsWithMinor (c k : ℕ) (x : z.G.CC) : Prop := ∃ (σ τ : z.G.De) (a b : M.B),
  σ.1 x = x + z.β a ∧ τ.1 x = x + z.β b ∧ ∃ i j, ¬ (p : ℤ_[p]) ^ k ∣ (c : ℤ_[p]) * (a i * b j - a j * b i)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cn
