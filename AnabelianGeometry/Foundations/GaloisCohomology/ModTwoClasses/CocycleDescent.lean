import Mathlib
import AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.GysinSequence

namespace PadicSections
namespace G
namespace QuotientCocycleDescent

open CharactersAndValuations (Z2 ModTwoCharacters IsLocallyConstantTwoCocycle IsLocallyConstantCoboundary₂ cup dd)

theorem totallyDisconnectedSpace_quotient_of_isClosed₂ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] (I : Subgroup H) [I.Normal] (hI : IsClosed (I : Set H)) :
    TotallyDisconnectedSpace (H ⧸ I) := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  ext x
  refine ⟨fun hx => ?_, fun hx => by rw [Set.mem_singleton_iff.1 hx]; exact mem_connectedComponent⟩
  rw [Set.mem_singleton_iff]
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  by_contra hne
  have hhI : h ∉ I := fun hh => hne ((QuotientGroup.eq_one_iff h).2 hh)
  have hs := ProfiniteGrp.closedSubgroup_eq_sInf_open (⟨I, hI⟩ : ClosedSubgroup H)
  have : h ∉ sInf {N : Subgroup H | IsOpen (N : Set H) ∧ I ≤ N} := by
    intro hm; apply hhI
    have : h ∈ ((⟨I, hI⟩ : ClosedSubgroup H) : Subgroup H) := by rw [hs]; exact hm
    exact this
  rw [Subgroup.mem_sInf] at this
  push Not at this
  obtain ⟨N, ⟨hNo, hIN⟩, hhN⟩ := this
  let U : Subgroup (H ⧸ I) := N.map (QuotientGroup.mk' I)
  have hUo : IsOpen (U : Set (H ⧸ I)) := by
    rw [Subgroup.coe_map]; exact QuotientGroup.isOpenMap_coe _ hNo
  have hUc : IsClopen (U : Set (H ⧸ I)) := ⟨Subgroup.isClosed_of_isOpen U hUo, hUo⟩
  have hsub := hUc.connectedComponent_subset (Subgroup.one_mem U)
  obtain ⟨n, hn, hnh⟩ := hsub hx
  apply hhN
  have hq : n⁻¹ * h ∈ I := QuotientGroup.eq.1 hnh
  have := N.mul_mem hn (hIN hq)
  simpa using this

end QuotientCocycleDescent
end G
end PadicSections
