import AbcConjecture.NumberFields.Effective.FreeScale.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.FreeScale.FreeScaleData
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone

theorem lift_constantTerm_bound (t X Y J c L : ℝ) (t1 : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (hY0 : 0 ≤ Y) (hY : Y ≤ J)
    (hJ : 8 * t ^ 31 ≤ J) (hc0 : 0 ≤ c) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have tp : 0 < t := by linarith
  have t17 : 0 < t ^ 17 := pow_pos tp 17
  have X0 : 0 ≤ X := le_trans (by positivity) hX
  have J0 : 0 ≤ J := le_trans (by positivity) hJ
  rw [le_div_iff₀ t17]
  have a1 : 2 * t ^ 19 * X * Y ≤ X * X * J / 2 := by
    have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY hY0 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 X0]
  have a2 : 4 * c * t ^ 29 * X * X ≤ X * X * J / 2 := by
    have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
      have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : t ^ 2 * t ^ 29 = t ^ 31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg X0 X0)]
  have a3 : X * X ≤ L ^ 2 := by rw [sq]; exact mul_le_mul hL hL X0 (X0.trans hL)
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) * t ^ 17
        = 2 * t ^ 19 * X * Y + 4 * c * t ^ 29 * X * X := by ring
    _ ≤ X * X * J := by linarith
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right a3 J0

theorem lift_error_bound (t L : ℝ) (k : ℕ) (t20 : 20 ≤ t) (hk : 15 ≤ k) (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have tp : 0 < t := by linarith
  have q : 0 ≤ 4 / t ^ 3 + 1 / t ^ 5 := by positivity
  have e : t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) = 4 * t ^ 2 * t ^ k + t ^ k := by
    field_simp
  have tk : 6 * t ^ 2 ≤ t ^ k := by
    have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    have e3 : t ^ 3 = t * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right t20 (sq_nonneg t)]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by rw [e]; nlinarith
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := mul_le_mul_of_nonneg_right hL q

end AbcNumberFields.E.FreeScale.FreeScaleData
