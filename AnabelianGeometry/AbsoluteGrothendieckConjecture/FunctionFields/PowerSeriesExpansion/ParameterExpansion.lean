import Mathlib

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open Polynomial
variable {k A : Type} [Field k] [CommRing A] [IsDomain A] (c : k →+* A) (τ : A)

theorem ringHom_eval_parameter_eq_coe_polynomial (j : A →+* PowerSeries k) (hc : ∀ a, j (c a) = PowerSeries.C a) (hX : j τ = PowerSeries.X)
    (P : k[X]) : j (eval₂ c τ P) = P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, Polynomial.coe_add]
  | monomial n a =>
    rw [eval₂_monomial, map_mul, map_pow, hc, hX, ← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X]

end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
