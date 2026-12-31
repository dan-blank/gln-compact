import Mathlib

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Polynomial Finset

theorem exists_one_add_pow_prime_eq {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (a : R) :
    ∃ q, (1 + a) ^ p = 1 + a ^ p + p * a + p * a ^ 2 * q := by
  have h1 : 1 ∈ Ioo 0 p := by simpa using hp.one_lt
  have h := add_pow_prime_eq hp a 1
  rw [← Finset.add_sum_erase _ _ h1] at h
  obtain ⟨q, hq⟩ : a ∣ ∑ k ∈ (Ioo 0 p).erase 1, a ^ (k - 1) * 1 ^ (p - k - 1) * ((p.choose k / p : ℕ) : R) := by
    refine Finset.dvd_sum fun k hk => ?_
    have : k - 1 ≠ 0 := by simp at hk; omega
    exact ((dvd_pow_self a this).mul_right _).mul_right _
  rw [hq] at h
  refine ⟨q, ?_⟩
  rw [add_comm 1 a, h]
  simp [Nat.div_self hp.pos]
  ring

theorem exists_one_add_mul_pow_prime_pow_eq₂ {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) {l : R} (hl : (1 + l) ^ p = 1) (w : R) (m : ℕ) :
    ∃ q, (1 + l * w) ^ p ^ (m + 1) = 1 - p ^ (m + 1) * l * (w ^ p - w + l * q) := by
  induction m with
  | zero =>
    obtain ⟨q₀, h₀⟩ := exists_one_add_pow_prime_eq hp l
    obtain ⟨q, h⟩ := exists_one_add_pow_prime_eq hp (l * w)
    refine ⟨w ^ p * q₀ - w ^ 2 * q, ?_⟩
    rw [hl] at h₀
    rw [zero_add, pow_one, h, mul_pow]
    linear_combination (-w ^ p) * h₀
  | succ m ih =>
    obtain ⟨q, h⟩ := ih
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
    set t := w ^ (n + 2) - w + l * q with ht
    set P : R := ((n + 2 : ℕ) : R)
    obtain ⟨q', h'⟩ := exists_one_add_pow_prime_eq hp (-(P ^ (m + 1) * l * t))
    refine ⟨q - P ^ m * t ^ 2 * (-(P ^ (m + 1) * l * t)) ^ n - P ^ (m + 1) * t ^ 2 * q', ?_⟩
    rw [pow_succ _ (m + 1), pow_mul, h, sub_eq_add_neg, h', pow_add _ n 2]
    generalize (-(P ^ (m + 1) * l * t)) ^ n = Z
    rw [show w ^ (n + 2) - w = t - l * q by rw [ht]; ring]
    ring

end ProPGrothendieck.AbsoluteGenusZero.N
