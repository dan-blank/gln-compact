import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem mem_closed_of_forall_openNormalSubgroup {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (C : Set G) (hC : IsClosed C) (x : G)
    (h : ∀ U : OpenNormalSubgroup G, ∃ c ∈ C, x⁻¹ * c ∈ U.toSubgroup) : x ∈ C := by
  by_contra hx
  have hW : IsOpen ((fun y => x * y) ⁻¹' Cᶜ) :=
    hC.isOpen_compl.preimage (continuous_const.mul continuous_id)
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW (by simpa using hx)
  obtain ⟨c, hc, hcu⟩ := h H
  have h4 : x⁻¹ * c ∈ (fun y => x * y) ⁻¹' Cᶜ := hH hcu
  simp only [Set.mem_preimage, Set.mem_compl_iff, mul_inv_cancel_left] at h4
  exact h4 hc

end G
end PadicSections

end
