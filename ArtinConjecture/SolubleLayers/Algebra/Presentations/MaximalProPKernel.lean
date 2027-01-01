import Mathlib
namespace ArtinSoluble
variable {G : Type*} [Group G] [TopologicalSpace G] (p : ℕ)

structure IsGalPExt (H U : Subgroup G) : Prop where
  isOpen : IsOpen (U : Set G)
  le : U ≤ H
  conj_mem : ∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U
  pow_mem : ∃ n : ℕ, ∀ h ∈ H, h ^ p ^ n ∈ U

variable {p} {H U U' : Subgroup G}

theorem IsGalPExt.refl (h : IsOpen (H : Set G)) : IsGalPExt p H H :=
  ⟨h, le_rfl, fun _ a _ b => mul_mem (mul_mem a b) (inv_mem a), 0, by simp⟩

theorem IsGalPExt.inf (h : IsGalPExt p H U) (h' : IsGalPExt p H U') : IsGalPExt p H (U ⊓ U') := by
  obtain ⟨n, hn⟩ := h.pow_mem
  obtain ⟨m, hm⟩ := h'.pow_mem
  refine ⟨h.isOpen.inter h'.isOpen, inf_le_left.trans h.le,
    fun a ha u hu => ⟨h.conj_mem a ha u hu.1, h'.conj_mem a ha u hu.2⟩, n + m, fun a ha => ⟨?_, ?_⟩⟩
  · rw [pow_add, pow_mul]; exact U.pow_mem (hn a ha) _
  · rw [pow_add, pow_mul']; exact U'.pow_mem (hm a ha) _

variable [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem IsGalPExt.normal (h : IsGalPExt p H U) : (U.subgroupOf H).Normal :=
  ⟨fun u hu g => h.conj_mem g g.2 u hu⟩

end ArtinSoluble
