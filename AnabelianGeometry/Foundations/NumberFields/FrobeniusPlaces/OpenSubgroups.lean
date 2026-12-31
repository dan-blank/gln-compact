import Mathlib

namespace PadicSections
namespace G
namespace OpenSubgroupCore

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem finiteIndex_of_isOpen_subgroup₃ (H : Subgroup G) (h : IsOpen (H : Set G)) : H.FiniteIndex := by
  have := H.quotient_finite_of_isOpen h
  exact Subgroup.finiteIndex_of_finite_quotient

end OpenSubgroupCore
end G
end PadicSections
