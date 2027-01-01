import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Lemmas
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} 

theorem form_pi_single_one₃ {h : ℕ} (c : Fin h → ℂ_[p]) (r : Fin h) : form c (Pi.single r 1) = c r := by
  unfold form
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'
    simp [Pi.single_apply, hr']
  · intro h'; exact absurd (Finset.mem_univ r) h'

theorem norm_frm_le_mul {g h : ℕ} (G : GaussField₂ p g) (c : Fin h → ℂ_[p]) (w : Fin h → G.CC) (C ε : ℝ) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hc : ∀ r, ‖c r‖ ≤ C) (hw : ∀ r, ‖w r‖ ≤ ε) : ‖G.frm c w‖ ≤ C * ε := by
  unfold GaussField₂.frm
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC hε) fun r _ => ?_
  rw [norm_mul, G.io_norm]
  exact mul_le_mul (hc r) (hw r) (norm_nonneg _) hC

end
end AbsoluteGrothendieck.LevelTower.Pp
