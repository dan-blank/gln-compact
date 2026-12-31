import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.FiniteOrbit
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.UnramifiedExtension
import Mathlib.NumberTheory.Padics.AddChar

noncomputable section
namespace ProPGrothendieck.SO.CurveTowers₂
open IntermediateField ProPGrothendieck.IR Filter Topology QuotientGroup
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E]
variable [MeasureValuedCocycles.Pf E]
theorem totallyDisconnectedSpace_quotient_closed (N : Subgroup E) [N.Normal] [IsClosed (N : Set E)] : TotallyDisconnectedSpace (E ⧸ N) := totallyDisconnectedSpace_iff_connectedComponent_one.2 (Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun x m => by_contra fun o => by
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((isOpen_compl_singleton (x := x)).preimage continuous_mk) (Ne.symm o)
  obtain ⟨g, a, b⟩ := (OpenSubgroup.isClopen ⟨V.toSubgroup.map (mk' N), isOpenMap_coe _ V.isOpen⟩).connectedComponent_subset (one_mem _) m
  exact v a b⟩)
omit hp
end ProPGrothendieck.SO.CurveTowers₂
