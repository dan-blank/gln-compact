import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteDifferences.PeriodicDivisibility

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open Finset

theorem pow_le_pow_one_add_div {s P : ℝ} {q : ℕ} (hq : 0 < q) (hs : 1 ≤ s) (hsq : s ^ q ≤ P) (n : ℕ) :
    s ^ n ≤ P ^ (1 + n / q) := by
  have hP : 1 ≤ P := (one_le_pow₀ hs).trans hsq
  have hn : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  calc s ^ n = (s ^ q) ^ (n / q) * s ^ (n % q) := by
        conv_lhs => rw [hn]
        rw [pow_add, pow_mul]
    _ ≤ P ^ (n / q) * P :=
        mul_le_mul (pow_le_pow_left₀ (pow_nonneg (by linarith) _) hsq _)
          ((pow_le_pow_right₀ hs (Nat.mod_lt n hq).le).trans hsq)
          (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    _ = P ^ (1 + n / q) := by rw [pow_add, pow_one, mul_comm]

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
