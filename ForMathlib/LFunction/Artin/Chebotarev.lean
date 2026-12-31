import ForMathlib.LFunction.Artin.Basic
import ForMathlib.NumberField.Discriminant.Basic
import ForMathlib.NumberField.Prime.Counting
later_mathlib

open ArithmeticFunction Complex Finset IsDedekindDomain LSeries Module Subgroup
open scoped Nat

namespace LSeries

noncomputable def smoothedCount (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' n, a n * (Real.log n ^ k / k ! / n ^ 2)

variable {a : ℕ → ℝ} (ha : (fun n => (a n : ℂ)) =O[⊤] ⇑Λ)
include ha

theorem abscissaOfAbsConv_lt_two : abscissaOfAbsConv (a ·) < (2 : ℂ).re :=
  (LSeriesSummable_of_isBigO_vonMangoldt (s := 3 / 2) ha
    (by norm_num)).abscissaOfAbsConv_le.trans_lt (mod_cast by norm_num)

theorem hasSum_smoothedCount_and_iteratedDeriv_eq (k : ℕ) :
    HasSum (fun n => a n * (Real.log n ^ k / k ! / n ^ 2)) (smoothedCount a k) ∧
      iteratedDeriv k (LSeries (a ·)) 2 = (-1) ^ k * k ! * smoothedCount a k := by
  have abscissa := abscissaOfAbsConv_lt_two ha
  have ne : (k ! : ℂ) ≠ 0 := mod_cast k.factorial_ne_zero
  have term_eq : term (logMul^[k] (a ·)) 2 =
      fun n => k ! * ((a n * (Real.log n ^ k / k ! / n ^ 2) : ℝ) : ℂ) := funext fun n => by
    have iterate (j : ℕ) : logMul^[j] (a ·) n = Real.log n ^ j * a n := by
      induction j <;> simp [Function.iterate_succ_apply', logMul, pow_succ', mul_assoc, *]
    simp [term_of_ne_zero', iterate, field]
  have summable : Summable (term (logMul^[k] (a ·)) 2) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissaOfAbsConv_logPowMul.trans_lt abscissa)
  rw [term_eq, summable_mul_left_iff ne, summable_ofReal] at summable
  exact ⟨summable.hasSum, by
    rw [LSeries_iteratedDeriv k abscissa, LSeries, term_eq, tsum_mul_left, ← ofReal_tsum, mul_assoc,
      smoothedCount]⟩

theorem smoothedCount_le_sum_Ioc_add (nonneg : ∀ n, 0 ≤ a n) {k N : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hN : 0 < N) (large : k + 1 ≤ θ * Real.log N) :
    smoothedCount a k ≤ (∑ n ∈ Ioc 0 N, a n) / 2 ^ k + θ * smoothedCount a (k + 1) := by
  let w (n : ℕ) := Real.log n ^ k / k ! / n ^ 2 * (1 - θ * Real.log n / (k + 1))
  have count (j) := (hasSum_smoothedCount_and_iteratedDeriv_eq ha j).1
  have series : HasSum (fun n => a n * w n) (smoothedCount a k - θ * smoothedCount a (k + 1)) := by
    convert! (count k).sub ((count (k + 1)).mul_left θ) using 2
    simp only [w, Nat.factorial_succ]
    push_cast
    field
  have early (n : ℕ) (pos : 0 < n) : w n ≤ 1 / 2 ^ k :=
    calc w n ≤ (2 * Real.log n) ^ k / k ! / n ^ 2 / 2 ^ k := by
          unfold w
          grw [sub_le_self _ (by positivity)]
          simp [mul_pow, field]
      _ ≤ Real.exp (2 * Real.log n) / n ^ 2 / 2 ^ k := by
          grw [Real.pow_div_factorial_le_exp _ (by positivity)]
      _ = 1 / 2 ^ k := by simp [two_mul, Real.exp_add, Real.exp_log, pos, field]
  have late (n : ℕ) (hn : n ∉ Ioc 0 N) : w n ≤ 0 := by
    obtain rfl | le : n = 0 ∨ N ≤ n := by grind
    · simp [w]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    grw [sub_nonpos, one_le_div (by positivity), large, le]
  rw [← sub_le_iff_le_add]
  calc _ ≤ ∑ n ∈ Ioc 0 N, a n * w n := sum_le_hasSum (α := ℝᵒᵈ) _
        (fun n hn => mul_nonpos_of_nonneg_of_nonpos (nonneg n) (late n hn)) series
    _ ≤ ∑ n ∈ Ioc 0 N, a n * (1 / 2 ^ k) :=
        sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (early n (mem_Ioc.1 hn).1) (nonneg n)
    _ = _ := by rw [← sum_mul, mul_one_div]

end LSeries

namespace NumberField

theorem RiemannHypothesis.abs_smoothedCount_sub_one_le {F : Type*} [Field F] [NumberField F]
    (hF : RiemannHypothesis F) (k : ℕ) : |smoothedCount (vonMangoldt F) k - 1| ≤
      (k + 1) * (16 * Real.log (10 * |(discr F : ℝ)| ^ 2)) / (5 / 4) ^ k := by
  have bounded := isBigO_vonMangoldt F
  have near : logDeriv (entireZeta F) =ᶠ[nhds 2]
      fun s => (s - 1)⁻¹ - LSeries (vonMangoldt F ·) s := by
    filter_upwards [(continuous_re.tendsto 2).eventually_const_lt (u := 1) (by simp)] with s hs
    simpa using logDeriv_eq_of_eq_zpow_mul_ofLogDeriv bounded (entireZeta_eq_mul_exp F) hs
  have pole : iteratedDeriv k (fun s : ℂ => (s - 1)⁻¹) 2 = (-1) ^ k * k ! := by
    simpa [iteratedDeriv_eq_iterate, show (2 : ℂ) - 1 = 1 by norm_num] using
      congrFun (iter_deriv_inv_linear_sub k (1 : ℂ) 1) 2
  have derivative : iteratedDeriv k (logDeriv (entireZeta F)) 2 =
      (-1) ^ (k + 1) * k ! * (smoothedCount (vonMangoldt F) k - 1 : ℝ) := by
    rw [near.iteratedDeriv_eq, iteratedDeriv_fun_sub (by fun_prop (disch := norm_num))
      (LSeries_analyticOnNhd _ 2 (abscissaOfAbsConv_lt_two bounded)).contDiffAt, pole,
      (hasSum_smoothedCount_and_iteratedDeriv_eq bounded k).2]
    push_cast
    ring
  calc _ = ‖iteratedDeriv k (logDeriv (entireZeta F)) 2‖ / k ! := by
        simp [derivative, k.factorial_ne_zero, -ofReal_sub]
    _ ≤ _ := by
        grw [hF.norm_iteratedDeriv_logDeriv_entireZeta_le k]
        simp [k.factorial_succ, field]

variable {L : Type} [Field L] [NumberField L] {G : Type*} [Group G] [Fintype G]
  [MulSemiringAction G L] [FaithfulSMul G L] {y k : ℕ}

variable (degree_le : finrank ℚ L ≤ y) (discr_le : Real.log |(discr L : ℝ)| ≤ y)
  (riemann : ∀ F : Subfield L, RiemannHypothesis F) (large : 100 ≤ y)
include discr_le riemann large

include degree_le

variable {P : ℕ → Prop} (hP : OutsideFewPrimes y P)
include hP

end NumberField
