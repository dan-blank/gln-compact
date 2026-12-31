import Functoriality.SmallRank.GroupTheory.Adequacy.Defs
import Mathlib.Algebra.Lie.CartanCriterion
import Functoriality.SmallRank.GroupTheory.Adequacy.Burnside
section

open Polynomial

noncomputable section
namespace AutomorphyLifting.Q.TruncatedExpLog

variable (K : Type) [Field K]

def logPoly (m : ℕ) : K[X] :=
  ∑ j ∈ Finset.range m, C ((-1 : K) ^ j / ((j : K) + 1)) * X ^ (j + 1)

def expPoly (m : ℕ) (L : K[X]) : K[X] :=
  ∑ k ∈ Finset.range m, C ((k.factorial : K)⁻¹) * L ^ k

theorem X_dvd_logPoly (m : ℕ) : (X : K[X]) ∣ logPoly K m :=
  Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (dvd_pow_self X (Nat.succ_ne_zero j)) _

variable [CharZero K]

theorem derivative_logPoly (m : ℕ) :
    derivative (logPoly K m) = ∑ j ∈ Finset.range m, (-X : K[X]) ^ j := by
  unfold logPoly
  rw [derivative_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : ((j : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [derivative_C_mul_X_pow]
  have : (-1 : K) ^ j / ((j : K) + 1) * ((j + 1 : ℕ) : K) = (-1) ^ j := by
    push_cast; field_simp
  rw [this, Nat.add_sub_cancel, neg_pow (X : K[X]) j]; simp

theorem mul_derivative_logPoly (m : ℕ) :
    (1 + X) * derivative (logPoly K m) = 1 - (-X : K[X]) ^ m := by
  rw [derivative_logPoly, ← mul_neg_geom_sum, sub_neg_eq_add]

theorem derivative_expPoly (n : ℕ) (L : K[X]) :
    derivative (expPoly K (n + 1) L) = expPoly K n L * derivative L := by
  unfold expPoly
  rw [derivative_sum, Finset.sum_range_succ', Finset.sum_mul]
  simp only [pow_zero, mul_one, derivative_C, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [derivative_C_mul, derivative_pow, Nat.add_sub_cancel]
  have hk : ((k + 1).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hk' : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have : ((k + 1).factorial : K)⁻¹ * ((k + 1 : ℕ) : K) = (k.factorial : K)⁻¹ := by
    rw [Nat.factorial_succ]; push_cast
    have h1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
  rw [← this, C_mul]
  simp only [map_natCast]
  ring

theorem one_add_X_mul_derivative_expPoly_logPoly (n : ℕ) : ∃ W : K[X],
    (1 + X) * derivative (expPoly K (n + 1) (logPoly K (n + 1))) =
      expPoly K (n + 1) (logPoly K (n + 1)) + X ^ n * W := by
  obtain ⟨L1, hL1⟩ := X_dvd_logPoly K (n + 1)
  have hs : expPoly K (n + 1) (logPoly K (n + 1)) = expPoly K n (logPoly K (n + 1)) +
      C ((n.factorial : K)⁻¹) * (logPoly K (n + 1)) ^ n := by
    unfold expPoly; rw [Finset.sum_range_succ]
  refine ⟨-(C ((n.factorial : K)⁻¹) * L1 ^ n) -
    expPoly K n (logPoly K (n + 1)) * ((-1) ^ (n + 1) * X), ?_⟩
  rw [derivative_expPoly, mul_left_comm, mul_derivative_logPoly, hs, hL1, neg_pow (X : K[X]) (n + 1)]
  ring

omit [CharZero K] in
theorem coeff_zero_expPoly (n : ℕ) : (expPoly K (n + 1) (logPoly K (n + 1))).coeff 0 = 1 := by
  have h0 : eval 0 (logPoly K (n + 1)) = 0 := by
    obtain ⟨L1, hL1⟩ := X_dvd_logPoly K (n + 1)
    rw [hL1]; simp
  rw [coeff_zero_eq_eval_zero]
  unfold expPoly
  rw [eval_finsetSum, Finset.sum_range_succ']
  simp [h0]

theorem dvd_expPoly_logPoly (m : ℕ) :
    (X : K[X]) ^ m ∣ expPoly K m (logPoly K m) - (1 + X) := by
  rcases m with _ | n
  · simp
  obtain ⟨W, hW⟩ := one_add_X_mul_derivative_expPoly_logPoly K n
  set F := expPoly K (n + 1) (logPoly K (n + 1)) with hF
  have hc0 : F.coeff 0 = 1 := coeff_zero_expPoly K n
  have hrec : ∀ i, i < n → ((i : K) + 1) * F.coeff (i + 1) + (i : K) * F.coeff i = F.coeff i := by
    intro i hi
    have h := congrArg (fun p => p.coeff i) hW
    simp only [coeff_add] at h
    have hz : (X ^ n * W : K[X]).coeff i = 0 := by
      rw [coeff_X_pow_mul']; simp [Nat.not_le.mpr hi]
    rw [hz, add_zero, add_mul, one_mul, coeff_add] at h
    rcases i with _ | i
    · simpa [coeff_derivative, mul_coeff_zero] using h
    · rw [coeff_X_mul, coeff_derivative, coeff_derivative] at h
      push_cast at h ⊢
      linear_combination h
  have hc1 : 0 < n → F.coeff 1 = 1 := by
    intro hn
    have := hrec 0 hn
    simpa [hc0] using this
  have hz : ∀ i, i + 2 ≤ n → F.coeff (i + 2) = 0 := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h := hrec 1 (by omega)
      have h1 : ((1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero 1
      have : (((1 : ℕ) : K) + 1) * F.coeff 2 = 0 := by
        have h' := h
        simp only [Nat.cast_one, one_mul] at h' ⊢
        linear_combination h'
      exact (mul_eq_zero.mp this).resolve_left h1
    | succ i ih =>
      intro hi
      have h := hrec (i + 2) (by omega)
      rw [ih (by omega), mul_zero, add_zero] at h
      have h1 : (((i + 2 : ℕ) : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (i + 2)
      exact (mul_eq_zero.mp h).resolve_left h1
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_add, coeff_one, coeff_X]
  rcases d with _ | _ | d
  · simp [hc0]
  · simp [hc1 (by omega)]
  · have := hz d (by omega)
    simp [this]

end AutomorphyLifting.Q.TruncatedExpLog
end
end
section

open scoped Matrix
open Polynomial

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q.TruncatedExpLog

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] {K : Type} [Field K]

theorem pow_card_zero {x : Matrix ι ι K} (hx : IsNilpotent x) : x ^ Fintype.card ι = 0 := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hx
  have h2 : x.charpoly = X ^ Fintype.card ι := sub_eq_zero.mp h.eq_zero
  have h3 := Matrix.aeval_self_charpoly x
  rwa [h2, map_pow, aeval_X] at h3

theorem aeval_logPoly (N : Matrix ι ι K) (m : ℕ) : aeval N (logPoly K m) =
    ∑ j ∈ Finset.range m, ((-1 : K) ^ j / ((j : K) + 1)) • N ^ (j + 1) := by
  unfold logPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

theorem aeval_expPoly (N : Matrix ι ι K) (m : ℕ) (L : K[X]) : aeval N (expPoly K m L) =
    ∑ k ∈ Finset.range m, ((k.factorial : K)⁻¹) • (aeval N L) ^ k := by
  unfold expPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, map_pow, Algebra.smul_def]

theorem truncated_log_eq_aeval_logPoly (u : Matrix ι ι K) : unipotentLog₃ u = aeval (u - 1) (logPoly K (Fintype.card ι)) :=
  (aeval_logPoly _ _).symm

theorem truncated_exp_aeval (N : Matrix ι ι K) (L : K[X]) :
    expN (aeval N L) = aeval N (expPoly K (Fintype.card ι) L) :=
  (aeval_expPoly _ _ _).symm

theorem truncated_log_pow_card_eq_zero {u : Matrix ι ι K} (hu : Unip u) : unipotentLog₃ u ^ Fintype.card ι = 0 := by
  obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd (X_dvd_logPoly K (Fintype.card ι)) (Fintype.card ι)
  rw [truncated_log_eq_aeval_logPoly, ← map_pow, hq, map_mul, map_pow, aeval_X, pow_card_zero hu, zero_mul]

theorem isNilpotent_truncated_log {u : Matrix ι ι K} (hu : Unip u) : IsNilpotent (unipotentLog₃ u) := ⟨_, truncated_log_pow_card_eq_zero hu⟩

variable [CharZero K]

theorem truncated_exp_truncated_log {u : Matrix ι ι K} (hu : Unip u) : expN (unipotentLog₃ u) = u := by
  obtain ⟨q, hq⟩ := dvd_expPoly_logPoly K (Fintype.card ι)
  have h : aeval (u - 1) (expPoly K (Fintype.card ι) (logPoly K (Fintype.card ι)) - (1 + X)) = 0 := by
    rw [hq, map_mul, map_pow, aeval_X, pow_card_zero hu, zero_mul]
  rw [map_sub, map_add, map_one, aeval_X, sub_eq_zero] at h
  rw [truncated_log_eq_aeval_logPoly, truncated_exp_aeval, h]
  abel

theorem rat_smul (q : ℚ) (y : Matrix ι ι K) : q • y = (q : K) • y := by
  ext i j
  simp [Matrix.smul_apply, Rat.smul_def]

theorem nilpotent_exp_eq_sum_range {x : Matrix ι ι K} {M : ℕ} (h : x ^ M = 0) :
    IsNilpotent.exp x = ∑ i ∈ Finset.range M, ((i.factorial : K)⁻¹) • x ^ i := by
  rw [IsNilpotent.exp_eq_sum h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rat_smul]
  push_cast
  rfl

theorem truncated_exp_eq_exp {x : Matrix ι ι K} (hx : IsNilpotent x) : expN x = IsNilpotent.exp x :=
  (nilpotent_exp_eq_sum_range (pow_card_zero hx)).symm

theorem truncated_exp_add {x y : Matrix ι ι K} (hc : Commute x y) (hx : IsNilpotent x) (hy : IsNilpotent y) :
    expN (x + y) = expN x * expN y := by
  rw [truncated_exp_eq_exp (hc.isNilpotent_add hx hy), truncated_exp_eq_exp hx, truncated_exp_eq_exp hy,
    IsNilpotent.exp_add_of_commute hc hx hy]

theorem truncated_exp_zero : expN (0 : Matrix ι ι K) = 1 := by
  rw [truncated_exp_eq_exp IsNilpotent.zero, IsNilpotent.exp_zero]

theorem truncated_exp_mul_neg {x : Matrix ι ι K} (hx : IsNilpotent x) : expN x * expN (-x) = 1 := by
  rw [truncated_exp_eq_exp hx, truncated_exp_eq_exp hx.neg, IsNilpotent.exp_mul_exp_neg_self hx]

theorem truncated_exp_nsmul {x : Matrix ι ι K} (hx : IsNilpotent x) (t : ℕ) :
    expN ((t : K) • x) = expN x ^ t := by
  induction t with
  | zero => simp [truncated_exp_zero]
  | succ t ih =>
    have hc : Commute ((t : K) • x) x := (Commute.refl x).smul_left _
    have e : ((t + 1 : ℕ) : K) • x = (t : K) • x + x := by push_cast; rw [add_smul, one_smul]
    rw [e, truncated_exp_add hc (hx.smul _) hx, ih, pow_succ]

theorem unipotent_truncated_exp {x : Matrix ι ι K} (hx : IsNilpotent x) : Unip (expN x) := by
  unfold Unip
  rw [truncated_exp_eq_exp hx]
  exact IsNilpotent.isNilpotent_exp_sub_one hx

theorem eq_zero_of_expN {z : Matrix ι ι K} (hz : IsNilpotent z) (h1 : expN z = 1) : z = 0 := by
  have key : ∀ k, z ^ (k + 1) = 0 → z = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      have h3 : z ^ (k + 3) = 0 := by rw [pow_succ, hk, zero_mul]
      have e := nilpotent_exp_eq_sum_range h3
      rw [← truncated_exp_eq_exp hz, h1, Finset.sum_range_succ', Finset.sum_range_succ'] at e
      have e2 := congrArg (fun w => z ^ k * w) e
      simp only [mul_add, Finset.mul_sum, Matrix.mul_smul] at e2
      have hs : ∀ i, z ^ k * z ^ (i + 1 + 1) = 0 := by
        intro i
        rw [← pow_add, show k + (i + 1 + 1) = (k + 2) + i by omega, pow_add, hk, zero_mul]
      simp only [hs, smul_zero, Finset.sum_const_zero, zero_add] at e2
      simpa [pow_succ] using e2.symm
  obtain ⟨m, hm⟩ := hz
  exact key m (by rw [pow_succ, hm, zero_mul])

theorem commute_truncated_exp (x : Matrix ι ι K) : Commute x (expN x) :=
  Commute.sum_right _ _ _ fun _ _ => ((Commute.refl x).pow_right _).smul_right _

theorem commute_truncated_log {x u : Matrix ι ι K} (h : Commute x u) : Commute x (unipotentLog₃ u) :=
  Commute.sum_right _ _ _ fun _ _ =>
    ((h.sub_right (Commute.one_right x)).pow_right _).smul_right _

theorem truncated_log_truncated_exp {x : Matrix ι ι K} (hx : IsNilpotent x) : unipotentLog₃ (expN x) = x := by
  have hu := unipotent_truncated_exp hx
  have hy := isNilpotent_truncated_log hu
  have hc : Commute x (unipotentLog₃ (expN x)) := commute_truncated_log (commute_truncated_exp x)
  have hz : expN (unipotentLog₃ (expN x) + (-x)) = 1 := by
    rw [truncated_exp_add hc.symm.neg_right hy hx.neg, truncated_exp_truncated_log hu, truncated_exp_mul_neg hx]
  have := eq_zero_of_expN (hc.symm.neg_right.isNilpotent_add hy hx.neg) hz
  exact (add_neg_eq_zero.mp this)

omit [CharZero K] in
theorem truncated_log_conj (u : Matrix ι ι K) (g : GL ι K) :
    unipotentLog₃ (g.val * u * g⁻¹.val) = g.val * unipotentLog₃ u * g⁻¹.val := by
  have e : g.val * u * g⁻¹.val - 1 = g.val * (u - 1) * g⁻¹.val := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
  unfold unipotentLog₃
  rw [e, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Units.conj_pow, Matrix.mul_smul, Matrix.smul_mul]

end AutomorphyLifting.Q.TruncatedExpLog

end
end
section

open scoped Matrix

noncomputable section
namespace AutomorphyLifting.Q.CartanCriterionCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

open Polynomial in
theorem nilp_of_trace_pow [CharZero K] (A : Matrix ι ι K)
    (h : ∀ k : ℕ, 0 < k → (A ^ k).trace = 0) : IsNilpotent A := by
  classical
  have hX : ∀ e : K[X], (aeval A (X * e)).trace = 0 := by
    intro e
    induction e using Polynomial.induction_on' with
    | add p q hp hq => simp only [mul_add, map_add, Matrix.trace_add, hp, hq, add_zero]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have e1 : (X * (C a * X ^ n) : K[X]) = C a * X ^ (n + 1) := by ring
      rw [e1, map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, Matrix.trace_smul, h _ (Nat.succ_pos n), smul_zero]
  have hm : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly hm 0
  set r := A.charpoly.rootMultiplicity 0
  have hnd' : ¬ (X : K[X]) ∣ q := by simpa using hnd
  have cop : IsCoprime ((X : K[X]) ^ (r + 1)) q :=
    IsCoprime.pow_left ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 hnd')
  obtain ⟨u, v, huv⟩ := cop
  have hkill : aeval A ((X : K[X]) ^ (r + 1) * q) = 0 := by
    have e1 : ((X : K[X]) ^ (r + 1) * q) = X * A.charpoly := by
      rw [hq]; simp only [map_zero, sub_zero]; ring
    rw [e1, map_mul, Matrix.aeval_self_charpoly, mul_zero]
  set E := aeval A (u * (X : K[X]) ^ (r + 1)) with hE
  have hidem : E * E = E := by
    have e1 : E - E * E = aeval A ((u * v) * ((X : K[X]) ^ (r + 1) * q)) := by
      have e2 : (u * v) * ((X : K[X]) ^ (r + 1) * q)
          = (u * X ^ (r + 1)) * (1 - u * X ^ (r + 1)) := by
        rw [← huv]; ring
      rw [e2, map_mul, map_sub, map_one, ← hE, mul_sub, mul_one]
    rw [map_mul, hkill, mul_zero] at e1
    exact (sub_eq_zero.1 e1).symm
  have htr : E.trace = 0 := by
    have e1 : (u * (X : K[X]) ^ (r + 1)) = X * (u * X ^ r) := by ring
    rw [hE, e1]; exact hX _
  have hE0 : E = 0 := by
    have hid : IsIdempotentElem (Matrix.toLinAlgEquiv' E) := by
      unfold IsIdempotentElem; rw [← map_mul, hidem]
    have h0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid (by
      show LinearMap.trace K _ (Matrix.toLin' E) = 0
      rw [Matrix.trace_toLin'_eq]; exact htr)
    simpa using h0
  refine ⟨r + 1, ?_⟩
  have e1 : (X : K[X]) ^ (r + 1) = X ^ (r + 1) * (u * X ^ (r + 1)) + v * (X ^ (r + 1) * q) := by
    linear_combination (-(X : K[X]) ^ (r + 1)) * huv
  have e2 := congrArg (aeval A) e1
  rw [map_add, map_mul, map_mul (aeval A) v, hkill, ← hE, hE0] at e2
  simpa using e2

end AutomorphyLifting.Q.CartanCriterionCasimir
end
end
