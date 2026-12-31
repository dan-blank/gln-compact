import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part17

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.R Multiplicative
open ProPGrothendieck.CurveTowers.C (c5_ad val_sub_le_of_le val_add_lt_of_lt pow_prime_pow_add_of_compatible_roots inv_prime_lt_one₄ c5_le1 c5_pol ultrametric_norm_add_le₃ norm_sub_le_of_norm_le_of_norm_le norm_mul_le_right_of_norm_le_one norm_pow_le_one_of_norm_le_one₃ norm_pow_sub_pow_le_norm_sub₇ norm_sub_sum_range_le_of_hasSum)
open ProPGrothendieck.CurveTowers.T.R (NegativePowerCoeff)
open AbsoluteGrothendieck.L0 (Qb)
theorem add_three_bounds_of_mul_sq_lt {p k n : ℕ} (o : 2 ≤ p) (h : (k + 3) * p ^ 2 < n) : k + 3 + p ≤ n ∧ (k + 3) * 2 ≤ n ∧ (k + 3) * p ≤ n :=
  have a : (k + 3) * p ≤ n := (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero p)).trans h.le
  ⟨(Nat.add_le_mul (by omega) o).trans a, (Nat.mul_le_mul_left _ o).trans a, a⟩
end ProPGrothendieck.CurveTowers.T.L
