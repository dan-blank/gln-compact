import Mathlib

open Matrix

namespace HeightLimitLattices.Hi

theorem le_of_growth {s t e C : ℕ} (h : ∀ δ : ℕ, (δ + 1) ^ s ≤ C * (e * δ + 1) ^ t) : s ≤ t := by
  by_contra hst
  push_neg at hst
  set δ := C * (e + 1) ^ t with hδ
  have h1 := h δ
  have h2 : (δ + 1) ^ (t + 1) ≤ (δ + 1) ^ s := Nat.pow_le_pow_right (Nat.succ_pos _) hst
  have h3 : (e * δ + 1) ^ t ≤ ((e + 1) * (δ + 1)) ^ t := Nat.pow_le_pow_left (by nlinarith) t
  have h4 : C * ((e + 1) * (δ + 1)) ^ t = δ * (δ + 1) ^ t := by rw [mul_pow, hδ]; ring
  have h6 : 0 < (δ + 1) ^ t := by positivity
  have h7 : (δ + 1) ^ t * (δ + 1) ≤ δ * (δ + 1) ^ t := by
    calc (δ + 1) ^ t * (δ + 1) = (δ + 1) ^ (t + 1) := (pow_succ _ _).symm
      _ ≤ (δ + 1) ^ s := h2
      _ ≤ C * (e * δ + 1) ^ t := h1
      _ ≤ C * ((e + 1) * (δ + 1)) ^ t := Nat.mul_le_mul_left C h3
      _ = δ * (δ + 1) ^ t := h4
  nlinarith

end HeightLimitLattices.Hi
