import Mathlib

noncomputable section
namespace AnalyticNumberTheory
open Complex
open scoped Real Classical

def expTwoPiI (z : ℂ) : ℂ := cexp (2 * π * I * z)

example : expTwoPiI (1 / 4) = I := by
  rw [expTwoPiI, show 2 * π * I * (1 / 4) = π / 2 * I by ring, exp_pi_div_two_mul_I]

lemma expTwoPiI_add (x y : ℂ) : expTwoPiI (x + y) = expTwoPiI x * expTwoPiI y := by
  rw [expTwoPiI, expTwoPiI, expTwoPiI, ← Complex.exp_add]; ring_nf

theorem expTwoPiI_intCast (n : ℤ) : expTwoPiI (n : ℂ) = 1 :=
  Complex.exp_eq_one_iff.2 ⟨n, by ring⟩

lemma norm_expTwoPiI (x : ℂ) : ‖expTwoPiI x‖ = Real.exp (-(2 * π * x.im)) := by
  rw [expTwoPiI, Complex.norm_exp]; simp

lemma norm_expTwoPiI_ofReal (r : ℝ) : ‖expTwoPiI (r : ℂ)‖ = 1 := by
  simp [expTwoPiI, Complex.norm_exp]

end AnalyticNumberTheory
