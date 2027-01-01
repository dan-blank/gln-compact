import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Pair

namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
open Classical Pointwise
variable {p : ℕ} [Fact p.Prime]

theorem chainCount_closed {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (V W : Subgroup G)
    (hV : IsClosed (V : Set G)) (hW : IsOpen (W : Set G)) (S : Set G) (hS : S ⊆ V)
    (h : ∀ v ∈ V, ∀ w ∈ W, (v * w ∈ S ↔ v ∈ S)) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro u hu
  by_cases huV : u ∈ V
  · refine ⟨u • (W : Set G), ?_, hW.smul u, ⟨1, W.one_mem, by simp⟩⟩
    rintro _ ⟨w, hw, rfl⟩ hS'
    exact hu ((h u huV w hw).mp (by simpa [smul_eq_mul] using hS'))
  · exact ⟨(V : Set G)ᶜ, fun x hx hxS => hx (hS hxS), hV.isOpen_compl, huV⟩

variable {X : Ctx p} {A : Arith X} 

end
end AbsoluteGrothendieck.LevelTower.Cn
