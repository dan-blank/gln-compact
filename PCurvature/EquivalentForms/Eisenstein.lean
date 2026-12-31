import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc

namespace PCurvatureTheory
open NumberField Finset
open scoped PowerSeries Polynomial

open Polynomial in
theorem exists_simple_root {R B : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing B] [Algebra R B]
    (hi : Function.Injective (algebraMap R B)) {y : B} (h : IsAlgebraic R y) : ∃ P : R[X], aeval y P = 0 ∧ aeval y P.derivative ≠ 0 := by
  obtain ⟨P, h0, hP⟩ := h
  induction P using (degree_lt_wf (R := R)).induction with | _ P ih
  by_cases h : aeval y P.derivative = 0
  · refine ih _ (degree_derivative_lt h0) (fun e => h0 ?_) h
    rw [eq_C_of_derivative_eq_zero e] at hP ⊢
    simpa [map_eq_zero_iff _ hi] using hP
  · exact ⟨P, hP, h⟩

open PowerSeries
variable {K : Type*} [Field K] [NumberField K] {y : K⟦X⟧}

theorem Eisenstein.exists_tail (h : IsAlgebraic K[X] y) : ∃ w : K⟦X⟧, y ∈ Algebra.adjoin K {X, w} ∧ ∃ g ∈ Algebra.adjoin K {X, w}, w = X * g := by
  have ha (f : K[X]) : algebraMap K[X] K⟦X⟧ f = f := by simp [algebraMap_apply']
  have cut {n : ℕ} {f : K[X]} (h : X ^ n ∣ (f : K⟦X⟧)) : ∃ g : K[X], (f : K⟦X⟧) = X ^ n * (g : K⟦X⟧) := by
    obtain ⟨g, rfl⟩ : Polynomial.X ^ n ∣ f := by simpa [X_pow_dvd_iff, Polynomial.X_pow_dvd_iff] using h
    exact ⟨g, by simp⟩
  obtain ⟨P, h0, h1⟩ := exists_simple_root (fun f g => by simp [ha]) h
  obtain ⟨e, c, U, hc, hU⟩ : ∃ (e : ℕ) (c : K) (U : K⟦X⟧), c ≠ 0 ∧ P.derivative.aeval y = X ^ e * (X * U + C c) :=
    ⟨_, _, _, constantCoeff_divXPowOrder_eq_zero_iff.not.2 h1, X_pow_order_mul_divXPowOrder.symm.trans (congrArg _ (eq_X_mul_shift_add_const _))⟩
  obtain ⟨z, t, rfl⟩ : ∃ (z : K⟦X⟧) (t : K[X]), y = X ^ (e + 2) * z + (t : K⟦X⟧) := ⟨_, _, eq_X_pow_mul_shift_add_trunc _ y⟩
  let B := Algebra.adjoin K {X, X * z}
  have hX : X ∈ B := Algebra.subset_adjoin (by simp)
  have hw : X * z ∈ B := Algebra.subset_adjoin (by simp)
  have hf (f : K[X]) : (f : K⟦X⟧) ∈ B := by
    rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (B.algebraMap_mem _) (pow_mem hX _)
  have hz : X ^ (e + 2) * z ∈ B := by rw [pow_succ, mul_assoc]; exact mul_mem (pow_mem hX _) hw
  have taylor (Q : K[X][X]) : ∃ k ∈ B, Q.aeval (X ^ (e + 2) * z + (t : K⟦X⟧)) =
      ((Q.eval t : K[X]) : K⟦X⟧) + ((Q.derivative.eval t : K[X]) : K⟦X⟧) * (X ^ (e + 2) * z) + k * (X ^ (e + 2) * z) ^ 2 := by
    obtain ⟨k, hk⟩ := (Q.map Polynomial.C).exists_mul_sq_add_linear_part_eq_eval_add (.C t) .X
    refine ⟨k.aeval (X ^ (e + 2) * z), ?_, ?_⟩
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      exact sum_mem fun i _ => mul_mem (ha _ ▸ hf _) (pow_mem hz _)
    · simp only [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hk
      have := congr(Polynomial.aeval (X ^ (e + 2) * z) $hk).trans (Polynomial.aeval_comp _)
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ha] at this
      rw [add_comm, ← this]
      ring
  obtain ⟨k, hk, e0⟩ := taylor P
  obtain ⟨l, -, e1⟩ := taylor P.derivative
  obtain ⟨v, hv⟩ := @cut (e + 1) (P.derivative.eval t - .C c * .X ^ e)
    ⟨U - ((P.derivative.derivative.eval t : K[X]) : K⟦X⟧) * X * z - l * X ^ (e + 3) * z ^ 2, by push_cast; linear_combination hU - e1⟩
  push_cast at hv
  obtain ⟨p, hp⟩ := @cut (2 * e + 2) (P.eval t)
    ⟨-(C c + X * (v : K⟦X⟧)) * z - k * (X * z) ^ 2, by linear_combination h0 - e0 - X ^ (e + 2) * z * hv⟩
  refine ⟨X * z, add_mem hz (hf t), z, ?_, rfl⟩
  have : c • z = -((p : K⟦X⟧) + (v : K⟦X⟧) * (X * z) + k * (X * z) ^ 2) := by
    rw [smul_eq_C_mul]
    exact X_pow_mul_cancel (k := 2 * e + 2) (by linear_combination h0 - e0 - X ^ (e + 2) * z * hv - hp)
  have : c • z ∈ B := this ▸ neg_mem (add_mem (add_mem (hf p) (mul_mem (hf v) hw)) (mul_mem hk (pow_mem hw 2)))
  simpa [hc] using B.smul_mem this c⁻¹

theorem eisenstein_house (h : IsAlgebraic K[X] y) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n, house (PowerSeries.coeff n y) ≤ C ^ (n + 1) := by
  obtain ⟨w, hy, g, hg, e⟩ := Eisenstein.exists_tail h
  let N (r : NNReal) (n : ℕ) (f : K⟦X⟧) : NNReal := ∑ k ∈ range n, ‖canonicalEmbedding K (coeff k f)‖₊ * r ^ k
  have mono (j : ℕ) (c : K) {r} (hr : r ≤ 1) (n) : N r n (monomial j c) ≤ ‖canonicalEmbedding K c‖₊ :=
    (sum_le_sum_of_ne_zero (t := {j}) fun k _ => by contrapose!; simp +contextual [coeff_monomial]).trans
      (by simpa using mul_le_of_le_one_right' (pow_le_one' hr j))
  have key {f} (hf : f ∈ Algebra.adjoin K {X, w}) : ∃ D, ∀ r ≤ 1, ∀ n, N r n w ≤ 1 → N r n f ≤ D := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain rfl | rfl := hf
      exacts [⟨_, fun r hr n _ => mono 1 1 hr n⟩, ⟨1, fun _ _ _ h => h⟩]
    | algebraMap c => exact ⟨_, fun r hr n _ => by simpa using mono 0 c hr n⟩
    | add f g _ _ hf hg =>
      obtain ⟨⟨D, hf⟩, E, hg⟩ := hf, hg
      refine ⟨D + E, fun r hr n h => le_trans ?_ (add_le_add (hf r hr n h) (hg r hr n h))⟩
      simp only [N, ← sum_add_distrib, map_add, ← add_mul]
      gcongr
      exact nnnorm_add_le _ _
    | mul f g _ _ hf hg =>
      obtain ⟨⟨D, hf⟩, E, hg⟩ := hf, hg
      refine ⟨D * E, fun r hr n h => le_trans ?_ (mul_le_mul' (hf r hr n h) (hg r hr n h))⟩
      simp only [N, sum_mul_sum]
      refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum_of_subset (range_subset_range.2 (n.sub_le i)))
      rw [← sum_range_diag_flip]
      refine sum_le_sum fun k _ => ?_
      grw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum, nnnorm_sum_le, sum_mul]
      refine sum_le_sum fun i hi => ?_
      grw [map_mul, nnnorm_mul_le, mul_mul_mul_comm, pow_mul_pow_sub _ (mem_range_succ_iff.1 hi)]
  obtain ⟨⟨D, hg⟩, E, hy⟩ := key hg, key hy
  obtain ⟨c, h1, hD, hE⟩ : ∃ c, 1 ≤ c ∧ D ≤ c ∧ E ≤ c := ⟨1 ⊔ D ⊔ E, by simp⟩
  have h0 : 0 < c := one_pos.trans_le h1
  have hr := inv_le_one_of_one_le₀ h1
  have hw (n : ℕ) : N c⁻¹ n w ≤ 1 := by
    induction n with
    | zero => simp [N]
    | succ n ih =>
      refine le_trans ?_ (mul_inv_le_one_of_le₀ ((hg _ hr n ih).trans hD) h0.le)
      simp [N, sum_range_succ', e, sum_mul, pow_succ, mul_assoc]
  refine ⟨c, h1, fun n => ?_⟩
  have := ((single_le_sum_of_canonicallyOrdered (self_mem_range_succ n)).trans (hy _ hr _ (hw (n + 1)))).trans hE
  rwa [inv_pow, mul_inv_le_iff₀ (by positivity), ← pow_succ'] at this

end PCurvatureTheory
