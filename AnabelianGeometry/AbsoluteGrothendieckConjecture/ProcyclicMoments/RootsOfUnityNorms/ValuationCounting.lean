import Mathlib

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms
noncomputable section
open Finset
variable (p : ℕ) [hp : Fact p.Prime]

theorem padicValNat_lt_of_lt_pow {e a : ℕ} (ha : a ≠ 0) (hae : a < p ^ e) : padicValNat p a < e := by
  have h1 : p ^ padicValNat p a ∣ a := pow_padicValNat_dvd
  have h2 : p ^ padicValNat p a ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) h1
  have h3 : p ^ padicValNat p a < p ^ e := lt_of_le_of_lt h2 hae
  exact (Nat.pow_lt_pow_iff_right hp.out.one_lt).1 h3

theorem one_div_totient_pow_sub {e v : ℕ} (hv : v < e) :
    (1 : ℝ) / ((p ^ (e - v)).totient : ℝ) = (p : ℝ) ^ v / ((p : ℝ) ^ (e - 1) * ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h0 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have he : e - v = (e - v - 1) + 1 := by omega
  rw [he, Nat.totient_prime_pow_succ hp.out]
  have hc : (((p ^ (e - v - 1) * (p - 1) : ℕ)) : ℝ) = (p : ℝ) ^ (e - v - 1) * ((p : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.out.one_le, Nat.cast_one]
  rw [hc]
  have hpe : (p : ℝ) ^ (e - 1) = (p : ℝ) ^ (e - v - 1) * (p : ℝ) ^ v := by
    rw [← pow_add]; congr 1; omega
  rw [hpe]
  have : (p : ℝ) ^ (e - v - 1) ≠ 0 := pow_ne_zero _ hp0
  have : (p : ℝ) ^ v ≠ 0 := pow_ne_zero _ hp0
  field_simp

theorem card_filter_pow_dvd_Icc (u j : ℕ) : #{a ∈ Icc 1 u | p ^ j ∣ a} = u / p ^ j := by
  have : Icc 1 u = Ioc 0 u := by ext a; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [this]; exact Nat.Ioc_filter_dvd_card_eq_div u (p ^ j)

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms
