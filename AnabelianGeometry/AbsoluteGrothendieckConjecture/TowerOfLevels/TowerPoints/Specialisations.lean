import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.CongruenceSubgroup02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Homogenisation02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.GaussFieldIndependence

namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}
open MvPolynomial

theorem tw_th {g : ℕ} (G : GaussField₂ p g) (c : Fin g → ℂ_[p]) (h : ∑ j, G.θ j * G.io (c j) = 0) : c = 0 := by
  have hl := (AbsoluteGrothendieck.LevelTower.Yy.gaussField_algebraicIndependent_theta G).linearIndependent
  have h2 : ∑ j, c j • G.θ j = 0 := by
    rw [← h]; exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm]; rfl
  funext j
  exact Fintype.linearIndependent_iff.mp hl c h2 j

end
end AbsoluteGrothendieck.LevelTower.Tw
