import Mathlib

namespace Maass.Automorphic.Series
open Filter Topology MeasureTheory Set Asymptotics
open scoped ContDiff
variable {J W : ℝ → ℂ} {a : ℕ → ℂ} {s : ℂ}

structure Rapid (W : ℝ → ℂ) : Prop where
  continuous : ContinuousOn W (Ioi 0)
  top (n : ℕ) : W =O[atTop] fun y => (y ^ n)⁻¹
  bot (n : ℕ) : W =O[𝓝[>] 0] fun y => y ^ n

theorem Rapid.transform (h : Rapid W) (s : ℂ) : MellinConvergent W s ∧ DifferentiableAt ℂ (mellin W) s := by
  obtain ⟨n, k⟩ := exists_nat_gt |s.re|
  obtain ⟨p, q⟩ := abs_lt.1 k
  have c := h.continuous.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  have u : W =O[atTop] (· ^ (-n : ℝ)) := by simpa using h.top n
  have v : W =O[𝓝[>] 0] (· ^ (- -n : ℝ)) := by simpa using h.bot n
  exact ⟨mellinConvergent_of_isBigO_rpow c u q v p, mellin_differentiableAt_of_isBigO_rpow c u q v p⟩

theorem mellin_series (c : MellinConvergent W (s - 1 / 2)) (S : LSeriesSummable a s)
    (e : ∀ y > 0, HasSum (fun n : ℕ => a n / √n * W (n * y)) (J y)) : mellin J (s - 1 / 2) = LSeries a s * mellin W (s - 1 / 2) := by
  let V (y : ℝ) := (y : ℂ) ^ (s - 1 / 2 - 1) • W y
  let T (n : ℕ) (y : ℝ) := LSeries.term a s n * n * V (n * y)
  have k n : IntegrableOn (T n) (Ioi 0) ∧ ∫ y in Ioi 0, T n y = LSeries.term a s n * ∫ y in Ioi 0, V y ∧
      ∫ y in Ioi 0, ‖T n y‖ = ‖LSeries.term a s n‖ * ∫ y in Ioi 0, ‖V y‖ := by
    obtain rfl | o := eq_or_ne n 0
    · simp [T]
    have p : (0 : ℝ) < n := by positivity
    refine ⟨Integrable.const_mul ((integrableOn_Ioi_comp_mul_left_iff V 0 p).2 (by rwa [mul_zero])) _, ?_⟩
    simp only [T, norm_mul, integral_const_mul, integral_comp_mul_left_Ioi V 0 p, integral_comp_mul_left_Ioi (‖V ·‖) 0 p]
    simp [mul_assoc, o]
  have m := integral_tsum_of_summable_integral_norm (fun n => (k n).1) ((S.norm.mul_right _).congr fun n => (k n).2.2.symm)
  rw [tsum_congr fun n => (k n).2.1, tsum_mul_right] at m
  refine (setIntegral_congr_fun measurableSet_Ioi fun y p => ?_).trans m.symm
  refine ((e y p).mul_left _).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  obtain rfl | o := eq_or_ne n 0
  · simp [T]
  have z : (n : ℂ) ≠ 0 := by simpa
  have : (n : ℂ) ^ s ≠ 0 := by simp [o]
  simp only [T, V, LSeries.term_of_ne_zero o, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg n.cast_nonneg (le_of_lt p), Real.sqrt_eq_rpow,
    Complex.ofReal_cpow n.cast_nonneg]
  push_cast [Complex.cpow_sub _ _ z, Complex.cpow_one, smul_eq_mul]
  field_simp

end Maass.Automorphic.Series
