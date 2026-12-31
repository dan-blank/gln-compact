import Mathlib

namespace PadicSections
namespace G

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

theorem exists_open_normal_notMem_of_ne_one (z : G) (hz : z ≠ 1) :
    ∃ V : Subgroup G, V.Normal ∧ IsOpen (V : Set G) ∧ z ∉ V := by
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := z)) (by simpa [eq_comm] using hz)
  exact ⟨H.toSubgroup, H.isNormal', H.isOpen, fun h => hH h rfl⟩

end

end G
end PadicSections
