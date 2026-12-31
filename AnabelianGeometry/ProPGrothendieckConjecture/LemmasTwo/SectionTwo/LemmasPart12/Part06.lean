import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open Module Filter Topology IntermediateField
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂)
variable {p : ℕ} [hp : Fact p.Prime]
theorem k1_fg {g n : ℕ} {P : Type} [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] (S : CuspidalExtension.ProPSurfaceGroup p g n P) {O : Subgroup P} (o : IsOpen (O : Set P)) :
    ∃ T : Finset O, ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ y ∈ T, y ∈ D) → ∀ y, y ∈ D := by
  classical
  let G := Subgroup.closure (Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (.ofAdd 1))
  have : Group.FG G := (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff _).2 ⟨_, rfl, Set.toFinite _⟩)
  have := O.quotient_finite_of_isOpen o
  have : O.FiniteIndex := O.finiteIndex_of_finite_quotient
  obtain ⟨T, e⟩ := (Subgroup.fg_of_index_ne_zero (O.subgroupOf G)).1
  let f : O.subgroupOf G →* O := (G.subtype.comp (Subgroup.subtype _)).codRestrict O fun x => x.2
  have d : Dense (G : Set P) := CuspidalExtension.mem_closed_subgroup_of_generators_mem₅ S G.topologicalClosure G.isClosed_topologicalClosure (fun i => subset_closure (Subgroup.subset_closure (by simp))) (fun i => subset_closure (Subgroup.subset_closure (by simp)))
    fun i => subset_closure (Subgroup.subset_closure (.inr ⟨i, rfl⟩))
  exact ⟨T.image f, fun D c h y => c.closure_subset_iff.2 (fun x m => (e.ge.trans ((Subgroup.closure_le (D.comap f)).2 fun z w => h _ (Finset.mem_image_of_mem f w))) (Subgroup.mem_top ⟨⟨x, m⟩, x.2⟩)) (d.preimage o.isOpenMap_subtype_val y)⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
