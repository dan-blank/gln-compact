import ForMathlib.Compatibility02.Lemmas

namespace Matrix

variable {F R S κ : Type*} [CommRing R] [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
  [FunLike F R S] [RingSeminormClass F R S] [Fintype κ] [DecidableEq κ] {ν : F} {A : Matrix κ κ R}
  {a c : κ → S}

theorem apply_sign_smul_prod_le (one_le : ν 1 ≤ 1) (le : ∀ i j, ν (A i j) ≤ a i * c j)
    (σ : Equiv.Perm κ) : ν (σ.sign • ∏ j, A (σ j) j) ≤ (∏ i, a i) * ∏ j, c j :=
  calc ν (σ.sign • ∏ j, A (σ j) j) = ν (∏ j, A (σ j) j) := by
        obtain sign_eq | sign_eq := Int.units_eq_one_or σ.sign <;> simp [sign_eq]
    _ ≤ ∏ j, ν (A (σ j) j) :=
        Finset.le_prod_of_submultiplicative_of_nonneg ν (apply_nonneg ν) one_le
          (map_mul_le_mul ν) _ _
    _ ≤ ∏ j, a (σ j) * c j := by
        gcongr with j
        exact le _ j
    _ = (∏ i, a i) * ∏ j, c j := by rw [Finset.prod_mul_distrib, Equiv.prod_comp σ a]

theorem det_mem_graded_sum_add_sum {M S : Type*} [AddCommMonoid M] [SetLike S R]
    [AddSubgroupClass S R] (𝒜 : M → S) [SetLike.GradedMonoid 𝒜] {T : Matrix κ κ R} {r c : κ → M}
    (h : ∀ i j, T i j ∈ 𝒜 (r i + c j)) : T.det ∈ 𝒜 (∑ i, r i + ∑ j, c j) := by
  rw [det_apply]
  refine sum_mem fun σ _ ↦ zsmul_mem ?_ _
  rw [← Equiv.sum_comp σ r, ← Finset.sum_add_distrib]
  exact SetLike.prod_mem_graded 𝒜 _ _ fun i _ ↦ h (σ i) i

end Matrix
