import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.BlockCompatibility

namespace AbsoluteGrothendieck.LevelTower.T2
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem t2_theta {g : ℕ} (G : GaussField₂ p g) (j : Fin g) : G.θ j ≠ 0 := by
  intro h
  have h1 := G.gauss (MvPolynomial.X j)
  rw [MvPolynomial.eval₂_X, h, norm_zero] at h1
  have h2 : mvPolynomialGaussNorm (MvPolynomial.X j : MvPolynomial (Fin g) G.C') = 1 := by
    simp [mvPolynomialGaussNorm, MvPolynomial.support_X, MvPolynomial.coeff_X]
  rw [h2] at h1
  exact zero_ne_one h1

end
end AbsoluteGrothendieck.LevelTower.T2
