import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.NonNormalStatements
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.AlgebraicClosure
import AnabelianGeometry.Foundations.PlacesAndClosedSubgroups.ClosedSubgroupFixing

noncomputable section

namespace PadicSections
namespace G

open IntermediateField Topology

section

variable {K : Type} [Field K]

theorem exists_open_normal_subgroup_subset (U : Set (HE.GK K)) (hU : IsOpen U) (h1 : (1 : HE.GK K) ∈ U) :
    ∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧ N.Normal ∧ (N : Set (HE.GK K)) ⊆ U := by
  obtain ⟨E, hfin, hnorm, hE⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K (HE.Cl K) U).1 (hU.mem_nhds h1)
  have := hfin
  exact ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen,
    HR.SeparableFixingClosedSubgroup.fixingSubgroup_normal_of_normal E hnorm, hE⟩

end

end G
end PadicSections
