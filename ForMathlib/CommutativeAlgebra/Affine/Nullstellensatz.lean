import ForMathlib.Compatibility02.Lemmas
later_mathlib

instance instIsJacobsonRingInt : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P _ ↦ by
  obtain rfl | ne := eq_or_ne P ⊥
  · refine eq_bot_iff.2 fun x hx ↦ show x = 0 from ?_
    obtain one | neg_one :=
      Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 hx x) <;> nlinarith
  · have := IsPrime.to_maximal_ideal ne
    exact Ideal.jacobson_eq_self_of_isMaximal
