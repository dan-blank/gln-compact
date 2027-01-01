import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.GeometricComponents

namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem tw_cyc_le {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {a b : F}
    (h : a ∈ Cyc b) : Cyc a ≤ Cyc b :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 h) (Subgroup.isClosed_topologicalClosure _)

theorem tw_cyc_self {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (a : F) : a ∈ Cyc a :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers a)

theorem tw_cyc_map {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (θ : F →* F)
    (hθ : Continuous θ) {a b : F} (h : a ∈ Cyc b) : θ a ∈ Cyc (θ b) := by
  have h1 : Cyc b ≤ (Cyc (θ b)).comap θ :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 (tw_cyc_self (θ b)))
      ((Subgroup.isClosed_topologicalClosure _).preimage hθ)
  exact h1 h

theorem tw_cyc_one {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {a : F}
    (h : a ∈ Cyc (1 : F)) : a = 1 := by
  have h1 : Cyc (1 : F) ≤ ⊥ :=
    Subgroup.topologicalClosure_minimal _ (by simp) (by simp)
  exact Subgroup.mem_bot.1 (h1 h)

end
end AbsoluteGrothendieck.LevelTower.Tw
