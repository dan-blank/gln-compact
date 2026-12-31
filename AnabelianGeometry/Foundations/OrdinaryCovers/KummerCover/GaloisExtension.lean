import Mathlib

noncomputable section

namespace PadicSections
namespace Z

open Polynomial

theorem exists_const_one_le_valuation_add {L k ι : Type} [Field L] [Field k] [Algebra k L] [Infinite k] [Fintype ι]
    (W : ValuationSubring L) (hW : ∀ c : k, algebraMap k L c ∈ W) (r : ι → L) :
    ∃ c : k, ∀ i, 1 ≤ W.valuation (r i + algebraMap k L c) := by
  classical
  have hsub : ∀ i, ({c : k | W.valuation (r i + algebraMap k L c) < 1} : Set k).Subsingleton := by
    intro i c1 h1 c2 h2
    by_contra hne
    have hd : c1 - c2 ≠ 0 := sub_ne_zero.2 hne
    have hu : IsUnit (⟨algebraMap k L (c1 - c2), hW _⟩ : W) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap k L (c1 - c2)⁻¹, hW _⟩, Subtype.ext ?_⟩
      change algebraMap k L (c1 - c2) * algebraMap k L (c1 - c2)⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hd, map_one]
    have h1v : W.valuation (algebraMap k L (c1 - c2)) = 1 := (W.valuation_eq_one_iff _).1 hu
    have heq : algebraMap k L (c1 - c2) =
        (r i + algebraMap k L c1) - (r i + algebraMap k L c2) := by
      rw [map_sub]; ring
    have hlt : W.valuation (algebraMap k L (c1 - c2)) < 1 := by
      rw [heq]
      exact lt_of_le_of_lt (W.valuation.map_sub _ _) (max_lt h1 h2)
    rw [h1v] at hlt
    exact lt_irrefl _ hlt
  have hfin : (⋃ i, ({c : k | W.valuation (r i + algebraMap k L c) < 1} : Set k)).Finite :=
    Set.finite_iUnion fun i => (hsub i).finite
  obtain ⟨c, -, hc⟩ := (Set.infinite_univ (α := k)).exists_notMem_finset hfin.toFinset
  refine ⟨c, fun i => ?_⟩
  by_contra h
  apply hc
  rw [Set.Finite.mem_toFinset, Set.mem_iUnion]
  exact ⟨i, not_le.1 h⟩

theorem prod_not_mem_of_one_le_valuation {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (W : ValuationSubring L)
    (x : ι → L) (h1 : ∀ i, 1 ≤ W.valuation (x i)) (i0 : ι) (h0 : x i0 ∉ W) :
    (∏ i, x i) ∉ W := by
  rw [← W.valuation_le_one_iff, not_le] at *
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  exact lt_of_lt_of_le h0 (le_mul_of_one_le_right' (Finset.one_le_prod' fun i _ => h1 i))

end Z
end PadicSections
