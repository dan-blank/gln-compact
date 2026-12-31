import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusPowerCongruence

open Polynomial

variable {R : Type} [CommRing R]

theorem contract_contract {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (f : R[X]) :
    contract a (contract b f) = contract (b * a) f := by
  ext n
  rw [coeff_contract ha, coeff_contract hb, coeff_contract (Nat.mul_ne_zero hb ha)]
  congr 1; ring

theorem contract_expand_mul {q : ℕ} (hq : q ≠ 0) (g f : R[X]) :
    contract q (expand R q g * f) = g * contract q f := by
  induction g using Polynomial.induction_on' with
  | add g1 g2 h1 h2 =>
    rw [map_add, add_mul, add_mul, ← h1, ← h2]
    ext n; simp [coeff_contract hq]
  | monomial k a =>
    ext n
    rw [coeff_contract hq, expand_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul',
      coeff_contract hq]
    have hq0 : 0 < q := Nat.pos_of_ne_zero hq
    by_cases hk : k ≤ n
    · have h1 : k * q ≤ n * q := Nat.mul_le_mul_right q hk
      rw [if_pos h1, if_pos hk]
      congr 2
      rw [Nat.sub_mul]
    · have h1 : ¬ k * q ≤ n * q := by
        intro h; exact hk (Nat.le_of_mul_le_mul_right h hq0)
      rw [if_neg h1, if_neg hk]

end FrobeniusPowerCongruence
end Hzk
end G
end PadicSections
