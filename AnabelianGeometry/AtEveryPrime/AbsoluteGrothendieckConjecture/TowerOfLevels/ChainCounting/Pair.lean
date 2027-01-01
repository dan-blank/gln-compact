import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Pair
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Lemmas


namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} 

theorem point_beta_zero₆_atEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : z.β 0 = 0 := by
  have h := top_beta_add_atEveryPrime z 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem eqv_one_apply₄_atEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) : Eqv z.β x ((1 : z.G.De).1 x) :=
  ⟨0, by rw [point_beta_zero₆_atEveryPrime, add_zero]; rfl⟩

end

end AbsoluteGrothendieck.LevelTower.Cn
