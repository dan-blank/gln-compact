import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open scoped Pointwise
section
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
theorem t2Space_of_profinite (G : Type) [Group G] [TopologicalSpace G] [Pf G] : T2Space G := inferInstance
theorem isClosed_procyclic_closure (y : G) : IsClosed (Cyc y : Set G) := Subgroup.isClosed_topologicalClosure _
theorem self_mem_procyclic_closure (y : G) : y ∈ Cyc y := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
theorem map_mem_procyclic_closure (f : G →* H) (hf : Continuous f) {y c : G} (h : c ∈ Cyc y) : f c ∈ Cyc (f y) := by
  have h1 : Cyc y ≤ (Cyc (f y)).comap f := by
    refine Subgroup.topologicalClosure_minimal _ ?_ ?_
    · rw [Subgroup.zpowers_le]
      exact self_mem_procyclic_closure (f y)
    · exact (isClosed_procyclic_closure (f y)).preimage hf
  exact h1 h
theorem isOpenMap_of_surjective_of_compact [CompactSpace G] [CompactSpace H] [T2Space H] (f : G →* H) (hf : Continuous f) (hs : Surjective f) : IsOpenMap f :=
  f.isOpenMap_of_sigmaCompact hs hf
theorem isOpenMap_of_isOpen_range_of_compact [CompactSpace G] [T2Space H] (f : G →* H) (hf : Continuous f) (ho : IsOpen (Set.range f)) : IsOpenMap f := by
  have : CompactSpace f.range := isCompact_iff_compactSpace.mp (by simpa using isCompact_range hf)
  have h1 : IsOpenMap f.rangeRestrict := isOpenMap_of_surjective_of_compact _ (continuous_induced_rng.2 hf) f.rangeRestrict_surjective
  have h2 : IsOpenMap (Subtype.val : f.range → H) := IsOpen.isOpenMap_subtype_val (by simpa using ho)
  exact h2.comp h1
end
end ProPGrothendieck.MotivicMarkedExtensions
