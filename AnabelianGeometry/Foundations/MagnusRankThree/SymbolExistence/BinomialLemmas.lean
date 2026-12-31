import Mathlib

namespace PadicSections
namespace MagnusRankThree
namespace SquareZeroPowers

theorem pow_p {A : Type} [CommRing A] {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {a : ℕ} (ha : 1 ≤ a)
    (Y : A) : ((p : A) ^ (2 * a + 1) * Y ^ 2) ∣
      ((1 + (p : A) ^ a * Y) ^ p - 1 - (p : A) ^ (a + 1) * Y) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have hsum : (1 + ((q + 2 : ℕ) : A) ^ a * Y) ^ (q + 2) = ∑ k ∈ Finset.range (q + 2 + 1),
      (((q + 2 : ℕ) : A) ^ a * Y) ^ k * 1 ^ (q + 2 - k) * ((q + 2).choose k : A) := by
    rw [add_comm]; exact add_pow _ _ _
  have key : (1 + ((q + 2 : ℕ) : A) ^ a * Y) ^ (q + 2) - 1 - ((q + 2 : ℕ) : A) ^ (a + 1) * Y =
      ∑ i ∈ Finset.range (q + 1),
        (((q + 2 : ℕ) : A) ^ a * Y) ^ (i + 2) * ((q + 2).choose (i + 2) : A) := by
    rw [hsum, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add, pow_one,
      Nat.choose_one_right]
    push_cast
    ring
  rw [key]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  rcases Nat.lt_or_ge i q with h | h
  · obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := i + 2) (by omega) (by omega)
    rw [hc]
    exact Dvd.intro ((((q + 2 : ℕ) : A) ^ a * Y) ^ i * (c : A)) (by push_cast; ring)
  · have hi' : i = q := by omega
    subst hi'
    rw [Nat.choose_self, Nat.cast_one, mul_one, mul_pow, ← pow_mul]
    exact mul_dvd_mul (pow_dvd_pow _ (by nlinarith)) (pow_dvd_pow _ (by omega))

theorem exists_one_add_pow_mul_pow_prime_pow_eq {A : Type} [CommRing A] {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {w : ℕ} (hw : 1 ≤ w)
    (Y : A) (j : ℕ) : ∃ Z : A, (1 + (p : A) ^ w * Y) ^ (p ^ j) =
      1 + (p : A) ^ (w + j) * Y + (p : A) ^ (2 * w + j) * Y ^ 2 * Z := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨Z, hZ⟩ := ih
    have e1 : (1 + (p : A) ^ w * Y) ^ (p ^ j) =
        1 + (p : A) ^ (w + j) * (Y + (p : A) ^ w * Y ^ 2 * Z) := by
      rw [hZ]; ring
    obtain ⟨Z', hZ'⟩ := pow_p hp hp3 (a := w + j) (by omega) (Y + (p : A) ^ w * Y ^ 2 * Z)
    refine ⟨Z + (p : A) ^ j * (1 + (p : A) ^ w * Y * Z) ^ 2 * Z', ?_⟩
    rw [pow_succ, pow_mul, e1]
    rw [sub_sub, sub_eq_iff_eq_add] at hZ'
    rw [hZ']
    ring

theorem pow_zero_of {A : Type} [CommRing A] {p N : ℕ} (hN : (p : A) ^ N = 0) (k : ℕ) (hk : N ≤ k) :
    (p : A) ^ k = 0 := by
  rw [← Nat.add_sub_cancel' hk, pow_add, hN, zero_mul]

theorem pow_one_eq {A : Type} [CommRing A] {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {w N : ℕ}
    (hw : 1 ≤ w) (hN : (p : A) ^ N = 0) (Y : A) : (1 + (p : A) ^ w * Y) ^ (p ^ N) = 1 := by
  obtain ⟨Z, hZ⟩ := exists_one_add_pow_mul_pow_prime_pow_eq hp hp3 hw Y N
  rw [hZ, pow_zero_of hN (w + N) (by omega), pow_zero_of hN (2 * w + N) (by omega)]
  ring

end SquareZeroPowers
end MagnusRankThree
end PadicSections
