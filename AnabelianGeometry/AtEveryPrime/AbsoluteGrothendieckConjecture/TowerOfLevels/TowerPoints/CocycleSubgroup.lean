import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.CocycleSubgroup
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Defs


namespace AbsoluteGrothendieck.W77.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem tw_a_mem_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (hd : d ∈ T.D) (u : T.KK) :
    T.a d u = T.act ⟨_, (hd : SemidirectProduct.inl d ∈ T.E)⟩ u := by
  simp only [Pre0AtEveryPrime.a, dif_pos (show SemidirectProduct.inl d ∈ T.E from hd)]

variable (Φ : FamAtEveryPrime A) (T : Pre0AtEveryPrime A) (τ : T.KK →+* Φ.C 0)

end

end AbsoluteGrothendieck.W77.Tw
