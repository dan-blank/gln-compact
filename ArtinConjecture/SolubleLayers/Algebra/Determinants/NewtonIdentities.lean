import ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur

namespace ArtinSoluble.Newton

open Polynomial Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {B : Type} [CommRing B]

theorem derivative_det (A : Matrix n n B[X]) : derivative A.det = (A.adjugate * A.map derivative).trace := by
  have (i : n) : (A.adjugate * A.map derivative) i i = (A.updateCol i fun j => derivative (A j i)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  simp only [trace, diag, this, det_apply', derivative_sum, derivative_intCast_mul, derivative_prod_finset,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), updateCol_self]
  congr 2
  exact Finset.prod_congr rfl fun j hj => (updateCol_ne (Finset.ne_of_mem_erase hj)).symm

theorem newton (M : Matrix n n B) (k : ℕ) : M.charpolyRev.coeff (k + 1) * (k + 1) =
    -∑ i ∈ Finset.range (k + 1), M.charpolyRev.coeff (k - i) * (M ^ (i + 1)).trace := by
  let M' := (C : B →+* B[X]).mapMatrix M
  let A : Matrix n n B[X] := 1 - (X : B[X]) • M'
  let T (i : ℕ) : B[X] := (A.adjugate * M' ^ (i + 1)).trace
  have h0 : derivative M.charpolyRev = -T 0 := by
    have : A.map derivative = -M' := Matrix.ext fun i j => by by_cases h : i = j <;> simp [A, M', h, one_apply]
    exact (derivative_det A).trans (by simp [this, T])
  have h1 (i : ℕ) : T i = M.charpolyRev * C (M ^ (i + 1)).trace + X * T (i + 1) := by
    have h : A.adjugate * (1 - (X : B[X]) • M') = M.charpolyRev • 1 := adjugate_mul A
    have h := congrArg (fun z => (z * M' ^ (i + 1)).trace) h
    have h2 : (M' ^ (i + 1)).trace = C (M ^ (i + 1)).trace := by
      simp only [M', ← map_pow]
      exact (AddMonoidHom.map_trace _ _).symm
    simp only [mul_sub, sub_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, one_mul, trace_sub, trace_smul, mul_assoc,
      ← pow_succ', smul_eq_mul, h2] at h
    exact sub_eq_iff_eq_add.1 h
  have h2 (m : ℕ) : T 0 = ∑ i ∈ Finset.range m, X ^ i * (M.charpolyRev * C (M ^ (i + 1)).trace) + X ^ m * T m := by
    induction m with
    | zero => simp
    | succ m ih => rw [ih, h1 m, Finset.sum_range_succ]; ring
  rw [← coeff_derivative, h0, h2 (k + 1), coeff_neg, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero,
    finsetSum_coeff]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by
    rw [coeff_X_pow_mul', if_pos (Finset.mem_range_succ_iff.1 hi), coeff_mul_C]

theorem coeff_zero (M : Matrix n n B) : M.charpolyRev.coeff 0 = 1 := by simp [coeff_zero_eq_eval_zero]

theorem charpolyRev_eq [IsDomain B] [CharZero B] {M N : Matrix n n B} (h : ∀ k : ℕ, (M ^ k).trace = (N ^ k).trace) :
    M.charpolyRev = N.charpolyRev := by
  ext k
  induction k using Nat.strong_induction_on with | _ k ih =>
  rcases k with _ | k
  · rw [coeff_zero, coeff_zero]
  refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero k) ?_
  rw [newton, newton]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [h, ih _ (by omega)]

end ArtinSoluble.Newton
