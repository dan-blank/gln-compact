import Mathlib
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
section
open Matrix
open scoped Classical
noncomputable section
namespace DworkFamily.C
namespace TransvectionFrobeniusFixed
variable {n : ℕ} {K : Type} [Field K]

lemma fix_transvection {q : ℕ} (hq : 0 < q) {i j : Fin n} (h : i ≠ j) :
    Fix q (transvection i j (1 : K)) := by
  intro a b
  have h01 : transvection i j (1 : K) a b = 0 ∨ transvection i j (1 : K) a b = 1 := by
    simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases h2 : i = a ∧ j = b
    · have h1 : a ≠ b := by
        rintro rfl
        exact h (h2.1.trans h2.2.symm)
      rw [if_pos h2, if_neg h1]
      simp
    · rw [if_neg h2]
      by_cases h1 : a = b <;> simp [h1]
  rcases h01 with h0 | h0 <;> rw [h0]
  · exact zero_pow hq.ne'
  · exact one_pow q

end TransvectionFrobeniusFixed

theorem nrm : NormaliserOfSpecialLinear := by
  intro p _ K _ _ _ n f Y hf hn hY
  have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
  generalize hqd : p ^ f = q at hq hY ⊢
  let F : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) K := (iterateFrobenius K p f).mapMatrix
  have hFe : ∀ M i j, F M i j = M i j ^ q := by
    intro M i j
    simp [F, RingHom.mapMatrix_apply, iterateFrobenius_def, hqd]
  have hF : ∀ M, Fix q M → F M = M := by
    intro M h
    ext i j
    rw [hFe]
    exact h i j
  obtain ⟨V, W, hVW, hWV⟩ : ∃ V W : Matrix (Fin n) (Fin n) K, V = Y.val ∧ W = Y⁻¹.val := ⟨_, _, rfl, rfl⟩
  have hVWm : V * W = 1 := by rw [hVW, hWV]; exact Y.mul_inv
  have hWVm : W * V = 1 := by rw [hVW, hWV]; exact Y.inv_mul
  have hFW : F W * F V = 1 := by rw [← map_mul, hWVm, map_one]
  have comm : ∀ i j : Fin n, i ≠ j → Commute (single i j (1 : K)) (W * F V) := by
    intro i j h
    have hdet : (transvection i j (1 : K)).det ≠ 0 := by
      rw [det_transvection_of_ne _ _ h]; exact one_ne_zero
    let A : GL (Fin n) K := GeneralLinearGroup.mkOfDetNeZero _ hdet
    have hA : A.val = transvection i j (1 : K) := rfl
    have hfix := TransvectionFrobeniusFixed.fix_transvection (K := K) (q := q) (by omega) h
    have key := hF _ (hY A (by rw [hA]; exact hfix) (by rw [hA, det_transvection_of_ne _ _ h]))
    rw [← hVW, ← hWV, hA, map_mul, map_mul, hF _ hfix] at key
    have hc : transvection i j (1 : K) * (W * F V) = (W * F V) * transvection i j (1 : K) := by
      generalize transvection i j (1 : K) = T at key
      calc T * (W * F V) = W * (V * T * W) * F V := by
            simp only [← mul_assoc]; rw [hWVm, one_mul]
        _ = W * (F V * T * F W) * F V := by rw [key]
        _ = (W * F V) * T * (F W * F V) := by simp only [mul_assoc]
        _ = (W * F V) * T := by rw [hFW, mul_one]
    have hc' : single i j (1 : K) * (W * F V) = (W * F V) * single i j (1 : K) := by
      simpa [transvection, add_mul, mul_add] using hc
    exact hc'
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (M := W * F V) (fun i j h => comm i j h)
  have hFV : F V = c • V := by
    calc F V = V * (W * F V) := by rw [← mul_assoc, hVWm, one_mul]
      _ = c • V := by
        rw [← hc]
        ext a b
        simp [scalar_apply, mul_diagonal, mul_comm]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hFV
    rw [hFV, mul_zero] at hFW
    exact zero_ne_one hFW
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c⁻¹) (n := q - 1) (by omega)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hμ
    exact inv_ne_zero hc0 hμ.symm
  have hμq : μ ^ q * c = μ := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hμ
    rw [pow_succ, hμ]
    field_simp
  refine ⟨Units.mk0 μ hμ0, fun i j => ?_⟩
  have he : Y.val i j ^ q = c * Y.val i j := by
    rw [← hVW, ← hFe, hFV, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.smul_apply, smul_eq_mul, Units.val_mk0, mul_pow, he, ← mul_assoc, hμq]

end DworkFamily.C
end
end
section
open Matrix
open scoped Classical
noncomputable section
namespace DworkFamily.C
namespace TransvectionTraceFixed
variable {n : ℕ} {K : Type} [Field K]

lemma trace_transvection {i j : Fin n} (h : i ≠ j) : trace (transvection i j (1 : K)) = (n : K) := by
  have h0 : trace (single i j (1 : K)) = 0 := by
    simp [trace, h]
  simp [transvection, trace_add, h0]

lemma fix_trace (p : ℕ) [Fact p.Prime] [CharP K p] (f : ℕ) {M : Matrix (Fin n) (Fin n) K}
    (h : Fix (p ^ f) M) : trace M ^ (p ^ f) = trace M := by
  have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have e : ∀ x : K, iterateFrobenius K p f x = x ^ (p ^ f) := fun x => by
    simp [iterateFrobenius_def]
  simp only [trace, diag_apply]
  rw [← e, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [e]; exact h i i

theorem core (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (n f : ℕ)
    (Y : GL (Fin n) K) (hf : 0 < f) (hn : 2 ≤ n)
    (hY : ∀ i j : Fin n, i ≠ j → Fix (p ^ f) (Y.val * transvection i j (1 : K) * Y⁻¹.val)) :
    ∃ μ : Kˣ, Fix (p ^ f) ((μ : K) • Y.val) := by
  have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
  generalize hqd : p ^ f = q at hq hY ⊢
  let F : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) K := (iterateFrobenius K p f).mapMatrix
  have hFe : ∀ M i j, F M i j = M i j ^ q := by
    intro M i j
    simp [F, RingHom.mapMatrix_apply, iterateFrobenius_def, hqd]
  have hF : ∀ M, Fix q M → F M = M := by
    intro M h
    ext i j
    rw [hFe]
    exact h i j
  obtain ⟨V, W, hVW, hWV⟩ : ∃ V W : Matrix (Fin n) (Fin n) K, V = Y.val ∧ W = Y⁻¹.val := ⟨_, _, rfl, rfl⟩
  have hVWm : V * W = 1 := by rw [hVW, hWV]; exact Y.mul_inv
  have hWVm : W * V = 1 := by rw [hVW, hWV]; exact Y.inv_mul
  have hFW : F W * F V = 1 := by rw [← map_mul, hWVm, map_one]
  have comm : ∀ i j : Fin n, i ≠ j → Commute (single i j (1 : K)) (W * F V) := by
    intro i j h
    have hfix := TransvectionFrobeniusFixed.fix_transvection (K := K) (q := q) (by omega) h
    have key := hF _ (hY i j h)
    rw [← hVW, ← hWV, map_mul, map_mul, hF _ hfix] at key
    have hc : transvection i j (1 : K) * (W * F V) = (W * F V) * transvection i j (1 : K) := by
      generalize transvection i j (1 : K) = T at key
      calc T * (W * F V) = W * (V * T * W) * F V := by
            simp only [← mul_assoc]; rw [hWVm, one_mul]
        _ = W * (F V * T * F W) * F V := by rw [key]
        _ = (W * F V) * T * (F W * F V) := by simp only [mul_assoc]
        _ = (W * F V) * T := by rw [hFW, mul_one]
    have hc' : single i j (1 : K) * (W * F V) = (W * F V) * single i j (1 : K) := by
      simpa [transvection, add_mul, mul_add] using hc
    exact hc'
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (M := W * F V) (fun i j h => comm i j h)
  have hFV : F V = c • V := by
    calc F V = V * (W * F V) := by rw [← mul_assoc, hVWm, one_mul]
      _ = c • V := by
        rw [← hc]
        ext a b
        simp [scalar_apply, mul_diagonal, mul_comm]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hFV
    rw [hFV, mul_zero] at hFW
    exact zero_ne_one hFW
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c⁻¹) (n := q - 1) (by omega)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hμ
    exact inv_ne_zero hc0 hμ.symm
  have hμq : μ ^ q * c = μ := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hμ
    rw [pow_succ, hμ]
    field_simp
  refine ⟨Units.mk0 μ hμ0, fun i j => ?_⟩
  have he : Y.val i j ^ q = c * Y.val i j := by
    rw [← hVW, ← hFe, hFV, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.smul_apply, smul_eq_mul, Units.val_mk0, mul_pow, he, ← mul_assoc, hμq]

end TransvectionTraceFixed

theorem projective_normaliser_SL : ProjectiveNormaliserSL := by
  intro p _ K _ _ _ n f Y hf hn hpn hY
  have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have hq : 0 < p ^ f := pow_pos (Fact.out : p.Prime).pos f
  refine TransvectionTraceFixed.core p K n f Y hf hn fun i j h => ?_
  have hdet : (transvection i j (1 : K)).det ≠ 0 := by
    rw [det_transvection_of_ne _ _ h]; exact one_ne_zero
  let A : GL (Fin n) K := GeneralLinearGroup.mkOfDetNeZero _ hdet
  have hA : A.val = transvection i j (1 : K) := rfl
  have hfix := TransvectionFrobeniusFixed.fix_transvection (K := K) (q := p ^ f) hq h
  obtain ⟨μ, hμ⟩ := hY A (by rw [hA]; exact hfix) (by rw [hA, det_transvection_of_ne _ _ h])
  rw [hA] at hμ
  have htr : trace (Y.val * transvection i j (1 : K) * Y⁻¹.val) = (n : K) := by
    rw [trace_mul_comm, ← mul_assoc, Y.inv_mul, one_mul, TransvectionTraceFixed.trace_transvection h]
  have hn0 : (n : K) ≠ 0 := fun h0 => hpn ((CharP.cast_eq_zero_iff K p n).1 h0)
  have hnq : (n : K) ^ (p ^ f) = n := by
    have := map_natCast (iterateFrobenius K p f) n
    rwa [iterateFrobenius_def] at this
  have hμ0 : (μ : K) ≠ 0 := μ.ne_zero
  have hμq : (μ : K) ^ (p ^ f) = μ := by
    have ht := TransvectionTraceFixed.fix_trace p f hμ
    rw [trace_smul, htr, smul_eq_mul, mul_pow, hnq] at ht
    exact mul_right_cancel₀ hn0 ht
  intro a b
  have hab := hμ a b
  rw [Matrix.smul_apply, smul_eq_mul, mul_pow, hμq] at hab
  exact mul_left_cancel₀ hμ0 hab

end DworkFamily.C
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R.D
open PolarisedDeformation
section lin
variable {n : ℕ} {K : Type} [Field K]

lemma innerAut_apply_eq_conj (X : GL (Fin n) K) (M : Mat n K) : C.inn X.val M = X.val * M * (X⁻¹).val := by
  rw [C.inn, Matrix.coe_units_inv]

lemma inv_val_of (X : GL (Fin n) K) (B : Mat n K) (h : X.val * B = 1) : (X⁻¹).val = B := by
  rw [Matrix.coe_units_inv]; exact Matrix.inv_eq_right_inv h

lemma inn_conj_apply (Y X : GL (Fin n) K) (M : Mat n K) :
    C.inn (Y⁻¹ * X * Y).val M = (Y⁻¹).val * C.inn X.val (Y.val * M * (Y⁻¹).val) * Y.val := by
  have h : (Y⁻¹ * X * Y)⁻¹ = Y⁻¹ * X⁻¹ * Y := by group
  rw [innerAut_apply_eq_conj, innerAut_apply_eq_conj, h]
  simp only [Units.val_mul, Matrix.mul_assoc]

lemma innerAut_conj_congr (Y X X' : GL (Fin n) K) (h : C.inn X.val = C.inn X'.val) :
    C.inn (Y⁻¹ * X * Y).val = C.inn (Y⁻¹ * X' * Y).val := by
  funext M; rw [inn_conj_apply, inn_conj_apply, h]

lemma innerAut_units_smul (A M : GL (Fin n) K) (c : Kˣ) (h : A.val = (c : K) • M.val) :
    C.inn A.val = C.inn M.val := by
  have hi : (A⁻¹).val = ((c⁻¹ : Kˣ) : K) • (M⁻¹).val := by
    apply inv_val_of
    rw [h, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp
  funext X
  rw [innerAut_apply_eq_conj, innerAut_apply_eq_conj, hi, h]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp

lemma gl_smul (c : Kˣ) (M : GL (Fin n) K) : ∃ M' : GL (Fin n) K, M'.val = (c : K) • M.val :=
  ⟨⟨(c : K) • M.val, ((c⁻¹ : Kˣ) : K) • (M⁻¹).val, by simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul],
    by simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩, rfl⟩

variable (p : ℕ) [Fact p.Prime] [CharP K p]

end lin

end DworkFamily.R.D
end
end
