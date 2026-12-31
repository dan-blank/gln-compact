import AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity
import AnabelianGeometry.Foundations.Valuations.NewtonBounds.Defs

noncomputable section

namespace PadicSections
namespace G
namespace IntegralRootsUniqueness

open Polynomial

theorem uniq {K : Type*} [Field K] (c : ℕ → K) (h0 : c 0 = 1) (s t : ℕ → K)
    (hs : ∀ N : ℕ, 1 ≤ N → (N : K) * c N = ∑ m ∈ Finset.Icc 1 N, s m * c (N - m))
    (ht : ∀ N : ℕ, 1 ≤ N → (N : K) * c N = ∑ m ∈ Finset.Icc 1 N, t m * c (N - m)) :
    ∀ m : ℕ, 1 ≤ m → s m = t m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h1 := hs (n + 1) hm
    have h2 := ht (n + 1) hm
    rw [Finset.sum_Icc_succ_top (by omega)] at h1 h2
    have hsum : ∑ k ∈ Finset.Icc 1 n, s k * c (n + 1 - k) =
        ∑ k ∈ Finset.Icc 1 n, t k * c (n + 1 - k) :=
      Finset.sum_congr rfl fun k hk => by
        simp only [Finset.mem_Icc] at hk
        rw [ih k (by omega) hk.1]
    simp only [Nat.sub_self, h0, mul_one] at h1 h2
    rw [hsum] at h1
    exact add_left_cancel (h1.symm.trans h2)

theorem integral {p : ℕ} [Fact p.Prime] {r : ℕ} (α : Fin r → PadicAlgCl p)
    (L : Polynomial (PadicAlgCl p)) (hL : L = ∏ i, (1 - C (α i) * X))
    (h0 : L.coeff 0 = 1) (hc : ∀ i, ‖L.coeff i‖ ≤ 1) (i : Fin r) : ‖α i‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hα : α i ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlt
    linarith
  have hy : ‖(α i)⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hlt
  have hev : L.eval (α i)⁻¹ = 0 := by
    rw [hL, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mul_inv_cancel₀ hα])
  rw [eval_eq_sum_range, Finset.sum_range_succ', pow_zero, h0, mul_one] at hev
  have hb : ‖∑ n ∈ Finset.range L.natDegree, L.coeff (n + 1) * (α i)⁻¹ ^ (n + 1)‖ ≤
      ‖(α i)⁻¹‖ := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro n _
    rw [norm_mul, norm_pow]
    calc ‖L.coeff (n + 1)‖ * ‖(α i)⁻¹‖ ^ (n + 1) ≤ 1 * ‖(α i)⁻¹‖ ^ (n + 1) := by
          gcongr
          exact hc _
      _ ≤ ‖(α i)⁻¹‖ := by
          rw [one_mul]
          exact pow_le_of_le_one (norm_nonneg _) hy.le (by omega)
  have hm : ∑ n ∈ Finset.range L.natDegree, L.coeff (n + 1) * (α i)⁻¹ ^ (n + 1) = -1 :=
    eq_neg_of_add_eq_zero_left hev
  rw [hm, norm_neg, norm_one] at hb
  linarith

end IntegralRootsUniqueness

end G
end PadicSections
