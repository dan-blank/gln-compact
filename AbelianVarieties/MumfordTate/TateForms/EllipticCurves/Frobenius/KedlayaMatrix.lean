import AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.CubicBezout
import AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.ReductionAtInfinity

open Polynomial
noncomputable section
namespace MumfordTateTateForms.KE
variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

theorem kedlaya_reduction_combination {O : Type} [CommRing O] (Q S₁ S₂ R R₁ : O[X]) (c c' t₀ t₁ : O) (n : ℕ)
    (h1 : C c * R = R₁ * Q ^ n + 2 * derivative S₁ * Q - (2 * (n : O[X]) - 1) * S₁ * derivative Q)
    (h2 : C c' * R₁ = C t₀ + C t₁ * X + 2 * derivative S₂ * Q + S₂ * derivative Q) :
    C (c' * c) * R = (C t₀ + C t₁ * X) * Q ^ n + 2 * derivative (C c' * S₁ + S₂ * Q ^ n) * Q
      - (2 * (n : O[X]) - 1) * (C c' * S₁ + S₂ * Q ^ n) * derivative Q := by
  have hd : derivative (C c' * S₁ + S₂ * Q ^ n) * Q =
      C c' * derivative S₁ * Q + derivative S₂ * Q ^ (n + 1) + (n : O[X]) * S₂ * Q ^ n * derivative Q := by
    rcases n with _ | n
    · simp only [derivative_add, derivative_mul, derivative_C, pow_zero, derivative_one]; push_cast; ring
    · simp only [derivative_add, derivative_mul, derivative_C, derivative_pow_succ, map_add, map_natCast, map_one]
      push_cast; ring
  rw [C_mul]
  linear_combination C c' * h1 + Q ^ n * h2 - 2 * hd

theorem kedlaya_natCast_dvd_padicInt_pow (e N : ℕ) (h0 : 0 < N) (hN : N < p ^ (e + 1)) : (N : ℤ_[p]) ∣ (p : ℤ_[p]) ^ e := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨s, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0.ne' p hp.one_lt.ne'
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
  have hs : s ≤ e := by
    have h1 : p ^ s < p ^ (e + 1) := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hu0) hN
    have := (pow_lt_pow_iff_right₀ hp.one_lt).mp h1
    omega
  have hU : IsUnit (u : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def]
    push_cast
    exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hu)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.cast_mul, Nat.cast_pow, pow_add]
  exact mul_dvd_mul_left _ hU.dvd

theorem kedlaya_padic_norm_two_eq_one (h : p ≠ 2) : ‖(2 : ℚ_[p])‖ = 1 := by
  have := Padic.norm_natCast_eq_one_iff (p := p) (n := 2)
  push_cast at this
  rw [this, Nat.Prime.coprime_iff_not_dvd Fact.out]
  intro hd
  exact h ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)

theorem kedlaya_C_sub_half_mul_two {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (n : ℕ) :
    C ((n : F) - 1 / 2) * 2 = 2 * (n : F[X]) - 1 := by
  have : ((n : F) - 1 / 2) * 2 = 2 * n - 1 := by rw [sub_mul, div_mul_cancel₀ (1 : F) h2]; ring
  rw [← map_natCast (C (R := F)) n, ← C_ofNat, ← C_1, ← C_mul, ← C_mul, ← C_sub, this]

theorem kedlaya_two_mul_add_one_le_three_pow (k : ℕ) : 2 * k + 1 ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem kedlaya_two_mul_pole_order_le_pow_succ (hp3 : 3 ≤ p) (k : ℕ) : 2 * (p * k + p / 2) ≤ p ^ (k + 1) := by
  have h1 : 2 * k + 1 ≤ p ^ k := (kedlaya_two_mul_add_one_le_three_pow k).trans (Nat.pow_le_pow_left hp3 k)
  have h2 : p * (2 * k + 1) ≤ p * p ^ k := Nat.mul_le_mul_left p h1
  have h3 : p * (2 * k + 1) = 2 * (p * k) + p := by ring
  rw [pow_succ']; omega

end MumfordTateTateForms.KE
