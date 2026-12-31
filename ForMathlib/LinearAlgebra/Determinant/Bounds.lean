import ForMathlib.Compatibility02.Lemmas

namespace Matrix

variable {F R S κ : Type*} [CommRing R] [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
  [FunLike F R S] [RingSeminormClass F R S] [Fintype κ] [DecidableEq κ] {ν : F} {A : Matrix κ κ R}
  {a c : κ → S}

theorem det_mem_graded_sum_add_sum {M S : Type*} [AddCommMonoid M] [SetLike S R]
    [AddSubgroupClass S R] (𝒜 : M → S) [SetLike.GradedMonoid 𝒜] {T : Matrix κ κ R} {r c : κ → M}
    (h : ∀ i j, T i j ∈ 𝒜 (r i + c j)) : T.det ∈ 𝒜 (∑ i, r i + ∑ j, c j) := by
  rw [det_apply]
  refine sum_mem fun σ _ ↦ zsmul_mem ?_ _
  rw [← Equiv.sum_comp σ r, ← Finset.sum_add_distrib]
  exact SetLike.prod_mem_graded 𝒜 _ _ fun i _ ↦ h (σ i) i

end Matrix
