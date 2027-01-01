import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.TransportChains02
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.Basic02
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.BlockCompatibility
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.TransportedVisibility

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

theorem cl_eqv_symm_atEveryPrime {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨0 - a, by rw [cl_beta_sub_atEveryPrime, cl_beta_zero_atEveryPrime]; ring⟩

theorem cl_eqv_trans_atEveryPrime {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) {x y w : z.G.CC} (h : Eqv z.β x y) (h' : Eqv z.β y w) :
    Eqv z.β x w := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [cl_beta_add_atEveryPrime]; ring⟩
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} 

end

end AbsoluteGrothendieck.LevelTower.Cl
