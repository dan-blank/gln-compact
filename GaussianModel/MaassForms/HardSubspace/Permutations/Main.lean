import GaussianModel.MaassForms.HardSubspace.Permutations.Completion
import GaussianModel.MaassForms.HardSubspace.Permutations.WidthRetention
import GaussianModel.MaassForms.HardSubspace.Permutations.PackedSubspace
import GaussianModel.MaassForms.HardSubspace.Permutations.PermutationCode

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations GaussianFoundations.Galois Finset Equiv Filter Topology
open scoped BigOperators
variable {K : Lin} [Tensor K] {α I : Type*} [Fintype α] [Fintype I] [DecidableEq I] {h : ℕ} [NeZero h]

theorem expect_card_selected : 𝔼 ω : I → Fin h, (#(selected ω) : ℝ) ≤ Fintype.card I / h := by
  simpa [expect_neg_distrib, neg_div] using expect_selected (I := I) (h := h) (φ := fun _ _ => -1) (d := 0) (by simp) (by simp)

theorem exists_lists (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (h) [NeZero h] {g : ℕ} (g0 : 0 < g) :
    ∃ σ : (I → Fin h) → Fin (Fintype.card I / g) → I, ∀ (Q : Partition K α) (π : α → I → I) (X) (B : _ → K.Sub Unit),
      (∀ ω t, SplitsBy Q (π · (σ ω t)) (B ω)) → ∃ B' : (I → Fin h) → K.Sub Unit,
        (∀ ω, ∀ i ∈ selected ω, SplitsBy Q (π · i) (B' ω)) ∧ 𝔼 ω, dist X (B' ω) ≤ 𝔼 ω, dist X (B ω) + g / h := by
  have (S : Finset I) : ∃ σ : Fin (Fintype.card I / g) → I, #S ≤ Fintype.card I / g → ∀ i ∈ S, ∃ t, σ t = i :=
    ⟨fun t => S.toList.getD t (Classical.arbitrary I), fun l i m =>
      let ⟨t, k, e⟩ := List.getElem_of_mem (mem_toList.2 m); ⟨⟨t, k.trans_le (by simpa)⟩, (List.getD_eq_getElem _ _ k).trans e⟩⟩
  choose σ e using this
  refine ⟨fun ω => σ (selected ω), fun Q π X B s => ⟨fun ω => if #(selected ω) ≤ Fintype.card I / g then B ω else ⊤, fun ω i m => ?_, ?_⟩⟩
  · beta_reduce; split_ifs with l
    · obtain ⟨t, rfl⟩ := e _ l i m; exact s ω t
    · exact fun _ _ _ => trivial
  calc _ ≤ 𝔼 ω, (dist X (B ω) + g * #(selected ω) / Fintype.card I) := expect_le_expect fun ω _ => by
        beta_reduce; split_ifs with l
        · exact le_add_of_nonneg_right (by positivity)
        rw [not_le, Nat.div_lt_iff_lt_mul g0, mul_comm] at l
        exact le_add_of_nonneg_of_le dist_nonneg (le_trans (by simp [dist_of_le le_top]) ((one_le_div (by positivity)).2 (mod_cast l.le)))
    _ ≤ 𝔼 ω, dist X (B ω) + g * (Fintype.card I / h) / Fintype.card I := by
      rw [expect_add_distrib, ← expect_div, ← mul_expect]; gcongr; exact expect_card_selected
    _ = _ := by congr 1; field_simp

theorem exists_constants {c d : ℝ} (c0 : 0 < c) (d0 : 0 < d) : ∃ g a : ℕ, 0 < g ∧ 8 / c * (10 / g : ℝ) ^ c + g / 2 ^ a ≤ d := by
  have t := ((tendsto_const_div_atTop_nhds_zero_nat (10 : ℝ)).rpow_const_nhds_zero c0).const_mul (8 / c)
  obtain ⟨g, p, l⟩ := ((eventually_gt_atTop 0).and (t.eventually_lt_const (u := d / 2) (by simpa))).exists
  obtain ⟨a, k⟩ := pow_unbounded_of_one_lt (g / (d / 2)) one_lt_two
  exact ⟨g, a, p, by linarith [(div_lt_comm₀ (by positivity) (by positivity)).1 k]⟩

variable [Complete K] (sep : Separating (⊤ : Class K)) (two : Halves K) (packs : (⊤ : SubField K).HasPackings)
include sep two packs

end Permutations

end Maass.HardSubspace₂
