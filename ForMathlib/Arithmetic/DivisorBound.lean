import ForMathlib.Elimination.DegreeHeightBounds
import ForMathlib.Growth.Ackermann
import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

theorem Nat.card_divisors_pow_le (k : ℕ) {N : ℕ} (pos : 0 < N) :
    N.divisors.card ^ k ≤ (2 * k) ^ (k * 2 ^ k) * N := by
  obtain rfl | hk := k.eq_zero_or_pos
  · simpa using pos.nat_succ_le
  have local_le (p v : ℕ) (hp : 2 ≤ p) :
      (v + 1) ^ k ≤ (if p < 2 ^ k then k ^ k else 1) * p ^ v := by
    split_ifs with small
    · grw [Nat.add_one_pow_le_pow_self_mul_two_pow, hp]
    · calc (v + 1) ^ k ≤ (2 ^ v) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ ≤ 1 * p ^ v := by grw [pow_right_comm, not_lt.1 small, one_mul]
  have card_le : {p ∈ N.primeFactors | p < 2 ^ k}.card ≤ 2 ^ k :=
    (Finset.card_le_card (t := Finset.range (2 ^ k)) (by grind)).trans (by simp)
  calc N.divisors.card ^ k = ∏ p ∈ N.primeFactors, (N.factorization p + 1) ^ k := by
        rw [Nat.card_divisors pos.ne', Finset.prod_pow]
    _ ≤ ∏ p ∈ N.primeFactors, (if p < 2 ^ k then k ^ k else 1) * p ^ N.factorization p :=
        Finset.prod_le_prod' fun p hp => local_le p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (k ^ k) ^ {p ∈ N.primeFactors | p < 2 ^ k}.card * N := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
          ← Nat.prod_primeFactors_pow_factorization pos.ne']
    _ ≤ (2 * k) ^ (k * 2 ^ k) * N := by
        rw [pow_mul]
        gcongr
        omega

theorem Nat.card_divisors_le_mul_of_le_pow {k N : ℕ} (hk : k ≠ 0) {X : ℝ} (hX : 0 ≤ X)
    (le : N ≤ X ^ k) :
    N.divisors.card ≤ (2 * k) ^ 2 ^ k * X := by
  obtain rfl | pos := N.eq_zero_or_pos
  · simpa using by positivity
  refine le_of_pow_le_pow_left₀ hk (by positivity) ?_
  grw [mul_pow _ X, ← pow_mul', ← le]
  exact_mod_cast Nat.card_divisors_pow_le k pos

theorem Nat.two_pow_card_primeFactors_le {N : ℕ} (pos : 0 < N) :
    2 ^ N.primeFactors.card ≤ N.divisors.card := by
  rw [Nat.card_divisors pos.ne']
  refine Finset.pow_card_le_prod _ _ _ fun p hp => ?_
  have ne : N.factorization p ≠ 0 := Finsupp.mem_support_iff.1 hp
  omega
