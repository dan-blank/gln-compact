import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.LogarithmicSeries
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.AsaiEulerFactor
open ArtinGaloisProofs.LocalFactorLogarithmicSeries (NegLogOneSubFunction exp_logSeries_eq_inv_one_sub₃ sum_sq_split)

theorem hasSum_even {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => if Even n then z ^ n / n else 0) (NegLogOneSubFunction (z * z) / 2) := by
  have hzz : ‖z * z‖ < 1 := by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz hz.le
  have he : HasSum (fun k : ℕ => (if Even (2 * k) then z ^ (2 * k) / ((2 * k : ℕ) : ℂ) else 0))
      (NegLogOneSubFunction (z * z) / 2) := by
    have := (Complex.hasSum_taylorSeries_neg_log hzz).div_const 2
    have hf : (fun k : ℕ => (if Even (2 * k) then z ^ (2 * k) / ((2 * k : ℕ) : ℂ) else 0)) =
        fun k : ℕ => (z * z) ^ k / (k : ℂ) / 2 := by
      funext k
      rw [if_pos (even_two_mul k), pow_mul, sq]
      push_cast
      ring
    rw [hf]; exact this
  have ho : HasSum (fun k : ℕ => (if Even (2 * k + 1) then z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ) else 0)) 0 := by
    have : (fun k : ℕ => (if Even (2 * k + 1) then z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ) else 0)) = fun _ => 0 := by
      funext k
      rw [if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k))]
    rw [this]; exact hasSum_zero
  have := HasSum.even_add_odd (f := fun n : ℕ => if Even n then z ^ n / (n : ℂ) else 0) he ho
  rw [add_zero] at this
  exact this

theorem hasSum_odd {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => if Odd n then z ^ n / n else 0) (NegLogOneSubFunction z - NegLogOneSubFunction (z * z) / 2) := by
  have := (Complex.hasSum_taylorSeries_neg_log hz).sub (hasSum_even hz)
  have hf : (fun n : ℕ => if Odd n then z ^ n / n else 0) =
      fun n : ℕ => z ^ n / n - (if Even n then z ^ n / n else 0) := by
    funext n
    rcases Nat.even_or_odd n with h | h
    · rw [if_neg (Nat.not_odd_iff_even.mpr h), if_pos h, sub_self]
    · rw [if_pos h, if_neg (Nat.not_even_iff_odd.mpr h), sub_zero]
  rw [hf]; exact this

theorem key {N : ℕ} (y : Fin N → ℂ) (hy : ∀ i, ‖y i‖ < 1) :
    ∃ A1 A2 : ℂ, HasSum (fun n : ℕ => if Odd n then (∑ i, y i ^ n) / n else 0) A1 ∧
      HasSum (fun n : ℕ => (∑ i, y i ^ n) ^ 2 / n) A2 ∧
      Complex.exp (A1 + A2 / 2) = (∏ i, (1 - y i)⁻¹) *
        ∏ p : {p : Fin N × Fin N // p.1 < p.2}, (1 - y p.1.1 * y p.1.2)⁻¹ := by
  have hyy : ∀ i j, ‖y i * y j‖ < 1 := fun i j => by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hy i) (hy j).le
  refine ⟨∑ i, (NegLogOneSubFunction (y i) - NegLogOneSubFunction (y i * y i) / 2), ∑ i, ∑ j, NegLogOneSubFunction (y i * y j), ?_, ?_, ?_⟩
  · have := hasSum_sum (s := Finset.univ) (fun i _ => hasSum_odd (hy i))
    convert this using 1
    funext n
    split_ifs with h
    · rw [Finset.sum_div]
    · simp
  · have := hasSum_sum (s := Finset.univ) (fun i _ =>
      hasSum_sum (s := Finset.univ) (fun j _ => Complex.hasSum_taylorSeries_neg_log (hyy i j)))
    have hf : (fun n : ℕ => (∑ i, y i ^ n) ^ 2 / n) =
        fun n : ℕ => ∑ i, ∑ j, (y i * y j) ^ n / n := by
      funext n
      rw [sq, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]
    rw [hf]; exact this
  · have hs := sum_sq_split (fun i j => NegLogOneSubFunction (y i * y j)) (fun i j => by rw [mul_comm])
    have : (∑ i, (NegLogOneSubFunction (y i) - NegLogOneSubFunction (y i * y i) / 2)) + (∑ i, ∑ j, NegLogOneSubFunction (y i * y j)) / 2 =
        ∑ i, NegLogOneSubFunction (y i) + ∑ p : {p : Fin N × Fin N // p.1 < p.2}, NegLogOneSubFunction (y p.1.1 * y p.1.2) := by
      rw [hs, Finset.sum_sub_distrib, ← Finset.sum_div]; ring
    rw [this, Complex.exp_add, Complex.exp_sum, Complex.exp_sum]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => exp_logSeries_eq_inv_one_sub₃ (hy i)
    · exact Finset.prod_congr rfl fun p _ => exp_logSeries_eq_inv_one_sub₃ (hyy _ _)

end ArtinGaloisProofs.AsaiEulerFactor
