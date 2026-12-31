module

public import Mathlib

@[expose] public section

open Finset

namespace AbcFoundations.Heights.MostPrimes

theorem half_le_log {P : ℕ} (hP : P.Prime) : (1 / 2 : ℝ) ≤ Real.log P := by
  have h2 : Real.log 2 ≤ Real.log P := Real.log_le_log two_pos (by exact_mod_cast hP.two_le)
  linarith [Real.log_two_gt_d9]

theorem card_primeFactors_le {u : ℤ} (h0 : u ≠ 0) {T : ℝ} (hu : (|u| : ℝ) ≤ Real.exp T) :
    (u.natAbs.primeFactors.card : ℝ) ≤ 2 * T := by
  have hpos : 0 < u.natAbs := Int.natAbs_pos.2 h0
  have hprod : ((∏ P ∈ u.natAbs.primeFactors, P : ℕ) : ℝ) ≤ Real.exp T := by
    refine le_trans (Nat.cast_le.2 (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd _))) ?_
    rwa [Nat.cast_natAbs, Int.cast_abs]
  have hne : ∀ P ∈ u.natAbs.primeFactors, (P : ℝ) ≠ 0 := fun P hP => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hP).ne_zero
  have hlog : ∑ P ∈ u.natAbs.primeFactors, Real.log P ≤ T := by
    rw [← Real.log_prod hne, Real.log_le_iff_le_exp (lt_of_le_of_ne (by positivity) (prod_ne_zero_iff.2 hne).symm)]
    rwa [Nat.cast_prod] at hprod
  have hcard := card_nsmul_le_sum u.natAbs.primeFactors (fun P => Real.log P) (1 / 2)
    fun P hP => half_le_log (Nat.prime_of_mem_primeFactors hP)
  rw [nsmul_eq_mul] at hcard
  linarith

end AbcFoundations.Heights.MostPrimes
