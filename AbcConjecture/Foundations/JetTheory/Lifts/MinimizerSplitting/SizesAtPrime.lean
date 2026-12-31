module

public import AbcConjecture.Foundations.JetTheory.Lifts.Shadow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
open HCone

theorem wd_le {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : wd η ≤ η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ pos]
  nlinarith

theorem sq_le_prime {C₀ : ℕ} (h₀ : 10 ≤ C₀) {J : ℝ} (hJ : 1 ≤ J) (p : PrimeWindow₂ C₀ J) : J ^ 2 ≤ (p.1 : ℕ) :=
  (pow_le_pow_right₀ hJ (by omega)).trans p.2.1

open Classical in
theorem card_node_le (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (m : ℕ) (c : K) :
    (Finset.univ.filter fun i : Fin (m + 1) => succNode K i = c).card ≤ (m + 1) / p + 1 := by
  rw [← Finset.card_range ((m + 1) / p + 1)]
  refine Finset.card_le_card_of_injOn (fun i => ((i : ℕ) + 1) / p) (fun i _ => ?_) fun i hi j hj e => ?_
  · exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right i.2)))
  · have mod : (i : ℕ) + 1 ≡ j + 1 [MOD p] :=
      (CharP.natCast_eq_natCast K p).1 ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
    have : (i : ℕ) + 1 = j + 1 := by
      rw [← Nat.div_add_mod (i + 1) p, ← Nat.div_add_mod (j + 1) p, mod, show (i + 1) / p = (j + 1) / p from e]
    exact Fin.ext (by omega)

end AbcFoundations.JetTheory.MinimizerSplitting
