import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.LinearFactors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.NormalisedForms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.NormalisedFormLimits
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.TransportedVisibility
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.ApproximantHyperplanes

namespace AbsoluteGrothendieck.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem theta_linearIndependent_io {g : ℕ} (G : GaussField₂ p g) (c : Fin g → ℂ_[p]) (h : ∑ j, G.θ j * G.io (c j) = 0) : c = 0 := by
  have hl := (gaussField_algebraicIndependent_theta G).linearIndependent
  have h2 : ∑ j, c j • G.θ j = 0 := by
    rw [← h]; exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm]; rfl
  funext j
  exact Fintype.linearIndependent_iff.mp hl c h2 j

end
end AbsoluteGrothendieck.LevelTower.Yy
