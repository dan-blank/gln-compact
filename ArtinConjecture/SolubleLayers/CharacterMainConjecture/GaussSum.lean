import Mathlib

namespace ArtinSoluble.C.GaussSum
open Finset Polynomial

variable {K : Type} [NormedField K] [IsUltrametricDist K] {p : ℕ} [hp : Fact p.Prime]

theorem norm_aeval_le {x : K} (hx : ‖x‖ = 1) (P : ℤ[X]) : ‖aeval x P‖ ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  simpa [hx] using IsUltrametricDist.norm_intCast_le_one K (P.coeff i)

theorem norm_sub_one_lt (hK : ‖(p : K)‖ < 1) {ζ : K} {n : ℕ} (h : ζ ^ p ^ n = 1) : ‖ζ - 1‖ < 1 := by
  have hn : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have h1 : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 (by rw [← norm_pow, h, norm_one])
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (X - 1 : ℤ[X]) 1 n
  have e : (ζ - 1) ^ p ^ n = p * aeval ζ ((1 - X) * r) := by
    have := congrArg (aeval ζ) hr
    simp [h] at this ⊢
    linear_combination -this
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) hn, ← norm_pow, e, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hK (norm_aeval_le h1 _)

end ArtinSoluble.C.GaussSum
