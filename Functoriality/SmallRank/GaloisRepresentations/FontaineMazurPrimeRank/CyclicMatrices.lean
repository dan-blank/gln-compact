import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.RationalTransvections
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Functoriality.SmallRank.GroupTheory.LarsenPink.TriangularNilpotentMatrices
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix

noncomputable section
namespace DworkFamily.F.Fr
open DworkFamily.R

section basic
variable {n : ℕ} {K : Type} [Field K]

def zc (M : Mat n K) (v : Fin n → K) : Mat n K := Matrix.of fun i t => ((M ^ t.val) *ᵥ v) i

def HasCyclicVectorScalarPower (M : Mat n K) : Prop := ∃ (v : Fin n → K) (a : K), (M ^ n) *ᵥ v = a • v ∧ (zc M v).det ≠ 0

def CyclicShiftMatrix₂ (n : ℕ) (K : Type) [Field K] : Mat n K := Matrix.of fun s t => if s.val = (t.val + 1) % n then 1 else 0

lemma cyclicVectorMatrix_smul (μ : K) (M : Mat n K) (v : Fin n → K) :
    zc (μ • M) v = zc M v * diagonal fun t : Fin n => μ ^ t.val := by
  ext i t
  simp [zc, Matrix.mul_diagonal, smul_pow, Matrix.smul_mulVec, mul_comm]

lemma hasCyclicVectorScalarPower_smul {M : Mat n K} {μ : K} (hμ : μ ≠ 0) (h : HasCyclicVectorScalarPower M) : HasCyclicVectorScalarPower (μ • M) := by
  obtain ⟨v, a, e, d⟩ := h
  refine ⟨v, μ ^ n * a, ?_, ?_⟩
  · rw [smul_pow, Matrix.smul_mulVec, e, smul_smul]
  · rw [cyclicVectorMatrix_smul, det_mul, det_diagonal]
    exact mul_ne_zero d (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ hμ)

lemma pow_n_eq {M : Mat n K} {v : Fin n → K} {a : K} (e : (M ^ n) *ᵥ v = a • v) (d : (zc M v).det ≠ 0) :
    M ^ n = a • 1 := by
  have h : M ^ n * zc M v = (a • 1) * zc M v := by
    ext i t
    have c : (M ^ n) * (M ^ t.val) = (M ^ t.val) * (M ^ n) := by rw [← pow_add, ← pow_add, add_comm]
    have : (M ^ n * zc M v) i t = ((M ^ n * M ^ t.val) *ᵥ v) i := by
      rw [← Matrix.mulVec_mulVec]
      simp [zc, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this, c, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul]
    simp [zc]
  have u : IsUnit (zc M v) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 d)
  exact u.mul_right_cancel h

lemma mul_zc_eq_zc_mul_cyclicShiftMatrix (hn : 0 < n) {R : Mat n K} (h1 : R ^ n = 1) (w : Fin n → K) : R * zc R w = zc R w * CyclicShiftMatrix₂ n K := by
  ext i t
  have l : (R * zc R w) i t = ((R ^ (t.val + 1)) *ᵥ w) i := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp [zc, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have r : (zc R w * CyclicShiftMatrix₂ n K) i t = ((R ^ ((t.val + 1) % n)) *ᵥ w) i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨(t.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n)]
    · simp [zc, CyclicShiftMatrix₂]
    · intro s _ hs
      have : ¬ s.val = (t.val + 1) % n := fun e => hs (Fin.ext e)
      simp [CyclicShiftMatrix₂, this]
    · simp
  have e : R ^ (t.val + 1) = R ^ ((t.val + 1) % n) := by
    rcases Nat.lt_or_ge (t.val + 1) n with c | c
    · rw [Nat.mod_eq_of_lt c]
    · have : t.val + 1 = n := by have := t.2; omega
      rw [this, Nat.mod_self, h1, pow_zero]
  rw [l, r, e]

def cyclicDeterminantPolynomial (R : Mat n K) : MvPolynomial (Fin n) K :=
  (Matrix.of fun i t : Fin n => ∑ k, MvPolynomial.C ((R ^ t.val) i k) * MvPolynomial.X k).det

lemma eval_zpol_eq_det (R : Mat n K) (w : Fin n → K) : MvPolynomial.eval w (cyclicDeterminantPolynomial R) = (zc R w).det := by
  rw [cyclicDeterminantPolynomial, RingHom.map_det]
  congr 1
  ext i t
  simp [zc, Matrix.mulVec, dotProduct]

lemma totalDegree_zpol_le (R : Mat n K) : (cyclicDeterminantPolynomial R).totalDegree ≤ n := by
  rw [cyclicDeterminantPolynomial, Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  have h1 : (∏ i, (Matrix.of fun i t : Fin n => ∑ k, MvPolynomial.C ((R ^ t.val) i k) *
      (MvPolynomial.X k : MvPolynomial (Fin n) K)) (σ i) i).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have : ∀ i : Fin n, ((Matrix.of fun i t : Fin n => ∑ k, MvPolynomial.C ((R ^ t.val) i k) *
        (MvPolynomial.X k : MvPolynomial (Fin n) K)) (σ i) i).totalDegree ≤ 1 := fun i => by
      simp only [Matrix.of_apply]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
    calc _ ≤ ∑ i : Fin n, 1 := Finset.sum_le_sum fun i _ => this i
      _ = n := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact h1
  · rw [h, Units.neg_smul, one_smul, MvPolynomial.totalDegree_neg]; exact h1

lemma exists_w (R : Mat n K) {v : Fin n → K} (hv : (zc R v).det ≠ 0) (S : Finset K) (hS : n < S.card) :
    ∃ w : Fin n → K, (∀ i, w i ∈ S) ∧ (zc R w).det ≠ 0 := by
  by_contra hc
  push Not at hc
  have hdeg : ∀ i, (cyclicDeterminantPolynomial R).degreeOf i < S.card := fun i =>
    lt_of_le_of_lt ((MvPolynomial.degreeOf_le_totalDegree _ i).trans (totalDegree_zpol_le R)) hS
  have Q0 := MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S) hdeg fun x hx => by
    rw [eval_zpol_eq_det]; exact hc x hx
  apply hv
  rw [← eval_zpol_eq_det, Q0, map_zero]
end basic

section fix
variable {n p f : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]

lemma fix_iff (M : Mat n K) : C.Fix (p ^ f) M ↔ (iterateFrobenius K p f).mapMatrix M = M := by
  constructor
  · intro h; ext i j; simpa [iterateFrobenius_def] using h i j
  · intro h i j
    have := congrFun (congrFun h i) j
    simpa [iterateFrobenius_def] using this

lemma fix_mul {A B : Mat n K} (a : C.Fix (p ^ f) A) (b : C.Fix (p ^ f) B) : C.Fix (p ^ f) (A * B) := by
  rw [fix_iff] at *; rw [map_mul, a, b]

lemma fix_pow {A : Mat n K} (a : C.Fix (p ^ f) A) (t : ℕ) : C.Fix (p ^ f) (A ^ t) := by
  rw [fix_iff] at *; rw [map_pow, a]

lemma fix_one : C.Fix (p ^ f) (1 : Mat n K) := by
  rw [fix_iff, map_one]

omit [Fact p.Prime] [CharP K p] in
lemma fix_smul {A : Mat n K} (a : C.Fix (p ^ f) A) {c : K} (hc : c ^ (p ^ f) = c) : C.Fix (p ^ f) (c • A) := by
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, hc, a i j]

lemma fix_det {A : Mat n K} (a : C.Fix (p ^ f) A) : A.det ^ (p ^ f) = A.det := by
  have := RingHom.map_det (iterateFrobenius K p f) A
  rw [(fix_iff A).1 a, iterateFrobenius_def] at this
  exact this

lemma fix_inv (A : GL (Fin n) K) (a : C.Fix (p ^ f) A.val) : C.Fix (p ^ f) A⁻¹.val := by
  rw [fix_iff] at *
  have h1 : A.val * A⁻¹.val = 1 := by simp
  have h2 := congrArg (iterateFrobenius K p f).mapMatrix h1
  rw [map_mul, map_one, a] at h2
  have := D.inv_val_of A _ h2
  exact this.symm

lemma fix_zc_of_fix {R : Mat n K} {w : Fin n → K} (a : C.Fix (p ^ f) R) (b : ∀ i, w i ^ (p ^ f) = w i) :
    C.Fix (p ^ f) (zc R w) := by
  intro i t
  have hm := (fix_iff _).1 (fix_pow a t.val)
  have : (((R ^ t.val) *ᵥ w) i) ^ (p ^ f) = ((R ^ t.val) *ᵥ w) i := by
    have e : ∀ x : K, x ^ (p ^ f) = iterateFrobenius K p f x := fun x => (iterateFrobenius_def p f x).symm
    rw [e]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← e, ← e, b k]
    congr 1
    exact (fix_pow a t.val) i k
  simpa [zc] using this

lemma exists_S [IsAlgClosed K] (hf : 0 < f) : ∃ S : Finset K, S.card = p ^ f ∧ ∀ x ∈ S, x ^ (p ^ f) = x := by
  have hpp : p.Prime := Fact.out
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hpp.one_lt
  have P0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  have sep : (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial K).Separable :=
    galois_poly_separable p _ (dvd_pow_self p hf.ne')
  refine ⟨(Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial K).roots.toFinset, ?_, fun x hx => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, FiniteField.X_pow_card_sub_X_natDegree_eq K hq]
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots P0] at hx
    simpa [Polynomial.IsRoot, sub_eq_zero] using hx
end fix
end DworkFamily.F.Fr
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace H
variable {n : ℕ} {K : Type} [Field K]

theorem inn_unit_smul (u : Kˣ) (B : GL (Fin n) K) : C.inn ((u : K) • B.val) = C.inn B.val := by
  have h := C.ProjectiveNormaliserDeterminant.inn_sc_mul u B
  rw [Units.val_mul, C.ProjectiveNormaliserDeterminant.sc_val] at h
  simpa using h

theorem inn_comp_inn (A B : GL (Fin n) K) : C.inn A.val ∘ C.inn B.val = C.inn (A * B).val := by
  funext M
  show C.inn A.val (C.inn B.val M) = _
  rw [C.ProjectiveNormaliserDeterminant.innerAut_val_apply, C.ProjectiveNormaliserDeterminant.innerAut_val_apply, C.ProjectiveNormaliserDeterminant.innerAut_val_apply, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc]

theorem key (A B D Z : GL (Fin n) K) (u : Kˣ) (h : C.inn A.val = C.inn (Z * B * Z⁻¹).val)
    (hD : D.val = (u : K) • B.val) : C.inn A.val ∘ C.inn Z.val = C.inn Z.val ∘ C.inn D.val := by
  rw [hD, inn_unit_smul, h, inn_comp_inn, inn_comp_inn]
  congr 2
  group

end H

end DworkFamily.R
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix

noncomputable section
namespace DworkFamily.F.Fr
open DworkFamily.R

section rc
variable {n p f : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
lemma exists_root_frobenius_pow_eq (q m : ℕ) (p1 : 1 ≤ q) (hm : Nat.Coprime m (q - 1)) (d : K) (hd : d ≠ 0) (hp : d ^ q = d) :
    ∃ e : K, e ≠ 0 ∧ e ^ q = e ∧ e ^ m = d := by
  have h1 : d ^ (q - 1) = 1 := by
    have : d ^ (q - 1) * d = 1 * d := by rw [← pow_succ, Nat.sub_add_cancel p1, hp, one_mul]
    exact mul_right_cancel₀ hd this
  have hb := Nat.gcd_eq_gcd_ab m (q - 1)
  rw [hm] at hb
  refine ⟨d ^ (Nat.gcdA m (q - 1)), zpow_ne_zero _ hd, ?_, ?_⟩
  · rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hp]
  · rw [← zpow_natCast, ← _root_.zpow_mul]
    have h2 : Nat.gcdA m (q - 1) * (m : ℤ) = 1 - ((q - 1 : ℕ) : ℤ) * Nat.gcdB m (q - 1) := by
      push_cast at hb ⊢; linarith
    rw [h2, zpow_sub₀ hd, zpow_one, _root_.zpow_mul, zpow_natCast, h1]
    simp

lemma exists_fixed_scaling_pow_eq_one_cyclic [IsAlgClosed K] (hf : 0 < f) (hn : 0 < n) (hco : Nat.Coprime n (p ^ f - 1)) (hq : n < p ^ f)
    (M : GL (Fin n) K) (hC : HasCyclicVectorScalarPower M.val) (hr : IsProjRational (p ^ f) M) :
    ∃ (ν : Kˣ) (R : Mat n K) (w : Fin n → K), R = (ν : K) • M.val ∧ C.Fix (p ^ f) R ∧ R ^ n = 1 ∧
      (∀ i, w i ^ (p ^ f) = w i) ∧ (zc R w).det ≠ 0 := by
  have hpp : p.Prime := Fact.out
  obtain ⟨μ, hμ⟩ := hr
  obtain ⟨v, a, e, d⟩ := hasCyclicVectorScalarPower_smul μ.ne_zero hC
  have hp := pow_n_eq e d
  have hMd : ((μ : K) • M.val).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) ((Matrix.isUnit_iff_isUnit_det _).1 M.isUnit).ne_zero
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hp
    have t2 := congrArg Matrix.det hp
    have ne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [Matrix.det_pow, Matrix.det_zero] at t2
    exact hMd (pow_eq_zero_iff hn.ne' |>.1 t2)
  have aq : a ^ (p ^ f) = a := by
    have := fix_pow hμ n ⟨0, hn⟩ ⟨0, hn⟩
    simpa [hp] using this
  obtain ⟨e', e0, eq', en⟩ := exists_root_frobenius_pow_eq (p ^ f) n (Nat.one_le_pow _ _ hpp.pos) hco a a0 aq
  let ν : Kˣ := Units.mk0 e'⁻¹ (inv_ne_zero e0) * μ
  have hR : (ν : K) • M.val = e'⁻¹ • ((μ : K) • M.val) := by
    simp [ν, smul_smul]
  have hF : C.Fix (p ^ f) ((ν : K) • M.val) := by
    rw [hR]; exact fix_smul hμ (by rw [inv_pow, eq'])
  have h1 : ((ν : K) • M.val) ^ n = 1 := by
    rw [hR, smul_pow, hp, smul_smul, inv_pow, en, inv_mul_cancel₀ a0, one_smul]
  have hz : (zc ((ν : K) • M.val) v).det ≠ 0 := by
    rw [hR, cyclicVectorMatrix_smul, det_mul, det_diagonal]
    exact mul_ne_zero d (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (inv_ne_zero e0))
  obtain ⟨S, S1, S2⟩ := exists_S (K := K) (p := p) hf
  obtain ⟨w, w1, w2⟩ := exists_w _ hz S (by rw [S1]; exact hq)
  exact ⟨ν, _, w, rfl, hF, h1, fun i => S2 _ (w1 i), w2⟩

theorem rc [IsAlgClosed K] (hf : 0 < f) (hn : 0 < n) (hco : Nat.Coprime n (p ^ f - 1)) (hq : n < p ^ f)
    (M₁ M₂ : GL (Fin n) K) (c₁ : HasCyclicVectorScalarPower M₁.val) (c₂ : HasCyclicVectorScalarPower M₂.val) (r₁ : IsProjRational (p ^ f) M₁) (r₂ : IsProjRational (p ^ f) M₂) :
    ∃ Z : GL (Fin n) K, C.Fix (p ^ f) Z.val ∧ C.inn M₁.val ∘ C.inn Z.val = C.inn Z.val ∘ C.inn M₂.val := by
  obtain ⟨ν₁, R₁, w₁, e₁, f₁, o₁, x₁, d₁⟩ := exists_fixed_scaling_pow_eq_one_cyclic hf hn hco hq M₁ c₁ r₁
  obtain ⟨ν₂, R₂, w₂, e₂, f₂, o₂, x₂, d₂⟩ := exists_fixed_scaling_pow_eq_one_cyclic hf hn hco hq M₂ c₂ r₂
  let Z₁ : GL (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero _ d₁
  let Z₂ : GL (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero _ d₂
  have m₁ : R₁ * Z₁.val = Z₁.val * CyclicShiftMatrix₂ n K := mul_zc_eq_zc_mul_cyclicShiftMatrix hn o₁ w₁
  have m₂ : R₂ * Z₂.val = Z₂.val * CyclicShiftMatrix₂ n K := mul_zc_eq_zc_mul_cyclicShiftMatrix hn o₂ w₂
  have i₂ : Z₂⁻¹.val * Z₂.val = 1 := by simp
  have i₂' : Z₂.val * Z₂⁻¹.val = 1 := by simp
  have hi : CyclicShiftMatrix₂ n K * Z₂⁻¹.val = Z₂⁻¹.val * R₂ := by
    calc CyclicShiftMatrix₂ n K * Z₂⁻¹.val = Z₂⁻¹.val * (Z₂.val * CyclicShiftMatrix₂ n K) * Z₂⁻¹.val := by
          rw [← Matrix.mul_assoc, i₂, Matrix.one_mul]
      _ = Z₂⁻¹.val * R₂ := by rw [← m₂, Matrix.mul_assoc, Matrix.mul_assoc, i₂', Matrix.mul_one]
  have key : R₁ * (Z₁ * Z₂⁻¹).val = (Z₁ * Z₂⁻¹).val * R₂ := by
    rw [Units.val_mul, ← Matrix.mul_assoc, m₁, Matrix.mul_assoc, hi, Matrix.mul_assoc]
  refine ⟨Z₁ * Z₂⁻¹, fix_mul (fix_zc_of_fix f₁ x₁) (fix_inv Z₂ (fix_zc_of_fix f₂ x₂)), ?_⟩
  rw [H.inn_comp_inn, H.inn_comp_inn]
  refine D.innerAut_units_smul _ _ (ν₁⁻¹ * ν₂) ?_
  rw [e₁, e₂, Matrix.smul_mul, Matrix.mul_smul] at key
  rw [Units.val_mul, Units.val_mul, Units.val_mul]
  rw [Units.val_mul] at key
  have : (ν₁ : K)⁻¹ • ((ν₁ : K) • (M₁.val * (Z₁.val * Z₂⁻¹.val))) =
      (ν₁ : K)⁻¹ • ((ν₂ : K) • (Z₁.val * Z₂⁻¹.val * M₂.val)) := by rw [key]
  rw [smul_smul, inv_mul_cancel₀ ν₁.ne_zero, one_smul, smul_smul] at this
  simpa using this
end rc

section mono
variable {n : ℕ} {K : Type} [Field K]

theorem mono (hn : n.Prime) (j : ℕ) (j0 : 0 < j) (jn : j < n) (M : Mat n K)
    (h : ∀ m : Fin n, ∃ c : K, c ≠ 0 ∧ M *ᵥ Pi.single m 1 =
      c • Pi.single (⟨(m.val + j) % n, Nat.mod_lt _ hn.pos⟩ : Fin n) 1) : HasCyclicVectorScalarPower M := by
  have hp := hn.pos
  let τ : ℕ → Fin n := fun t => ⟨(t * j) % n, Nat.mod_lt _ hp⟩
  have claim : ∀ t : ℕ, ∃ b : K, b ≠ 0 ∧ (M ^ t) *ᵥ Pi.single (τ 0) 1 = b • Pi.single (τ t) 1 := by
    intro t
    induction t with
    | zero => exact ⟨1, one_ne_zero, by rw [pow_zero, Matrix.one_mulVec, one_smul]⟩
    | succ t ih =>
      obtain ⟨b, b0, e⟩ := ih
      obtain ⟨c, c0, e'⟩ := h (τ t)
      refine ⟨c * b, mul_ne_zero c0 b0, ?_⟩
      have hτ : (⟨((τ t).val + j) % n, Nat.mod_lt _ hp⟩ : Fin n) = τ (t + 1) := by
        apply Fin.ext
        simp only [τ, Nat.add_mul, one_mul, Nat.mod_add_mod]
      rw [pow_succ', ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, e', hτ, smul_smul, mul_comm]
  choose b b0 hb using claim
  have ht : τ n = τ 0 := Fin.ext (by simp [τ])
  refine ⟨Pi.single (τ 0) 1, b n, by rw [hb n, ht], ?_⟩
  have inj : Function.Injective (fun t : Fin n => τ t.val) := by
    intro s t e
    have e1 : (s.val * j) % n = (t.val * j) % n := congrArg Fin.val e
    have co : Nat.gcd n j = 1 := (Nat.Prime.coprime_iff_not_dvd hn).2 fun d => by
      have := Nat.le_of_dvd j0 d; omega
    have e2 : s.val ≡ t.val [MOD n] := Nat.ModEq.cancel_right_of_coprime co e1
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt e2 s.2 t.2)
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)
  have hz : zc M (Pi.single (τ 0) 1) = (diagonal fun t : Fin n => b t.val).submatrix e.symm id := by
    ext i t
    have : e t = τ t.val := rfl
    simp only [zc, Matrix.of_apply, hb, Pi.smul_apply, Matrix.submatrix_apply, id, diagonal_apply]
    by_cases c : e.symm i = t
    · subst c
      have : τ (e.symm i).val = i := by rw [← this]; simp
      simp [this]
    · have c' : i ≠ τ t.val := fun x => c (by rw [x, ← this]; simp)
      simp [c, c', Pi.single_apply]
  rw [hz, Matrix.det_permute, det_diagonal]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun i _ => b0 _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign e.symm) with h | h <;> simp [h]

def sg (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) := Equiv.addRight 1

lemma cyclicShiftMatrix_eq_permMatrix (n : ℕ) [NeZero n] : CyclicShiftMatrix₂ n K = ((sg n)⁻¹).permMatrix K := by
  ext s t
  have : ((sg n)⁻¹ s = t) ↔ s.val = (t.val + 1) % n := by
    rw [Equiv.Perm.inv_eq_iff_eq, sg, Equiv.coe_addRight, Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  by_cases c : s.val = (t.val + 1) % n
  · have c' := this.2 c
    simp [CyclicShiftMatrix₂, c, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, c']
  · have c' := fun x => c (this.1 x)
    simp [CyclicShiftMatrix₂, c, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    exact c'

open scoped Fin.NatCast Fin.CommRing in
lemma sg_pow_eq_one (n : ℕ) [NeZero n] : sg n ^ n = 1 := by
  have h : ∀ (t : ℕ) (i : Fin n), (sg n ^ t) i = i + (t : Fin n) := by
    intro t i
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, sg, Equiv.coe_addRight, Nat.cast_succ]
      exact add_assoc _ _ _
  ext i
  rw [h, Fin.natCast_self, add_zero]
  rfl

lemma det_cyclicShiftMatrix (n : ℕ) [NeZero n] (ho : Odd n) : (CyclicShiftMatrix₂ n K).det = 1 := by
  have h1 : Equiv.Perm.sign ((sg n)⁻¹) ^ n = 1 := by
    rw [← map_pow, inv_pow, sg_pow_eq_one, inv_one, map_one]
  have h2 : Equiv.Perm.sign ((sg n)⁻¹) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ((sg n)⁻¹)) with h | h
    · exact h
    · rw [h, ho.neg_one_pow] at h1
      exact absurd h1 (by decide)
  rw [cyclicShiftMatrix_eq_permMatrix, Matrix.det_permutation, h2]
  simp

end mono
end DworkFamily.F.Fr
end
end
section

open scoped Matrix Classical commutatorElement MatrixGroups
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix

noncomputable section
namespace DworkFamily.F.Fr
open DworkFamily.R

section el
variable {n : ℕ} {K : Type} [Field K]

lemma single_neg' (i j : Fin n) (a : K) : single i j (-a) = -single i j a := by
  ext x y; simp [single_apply]; split_ifs <;> simp

lemma s0 {i j k l : Fin n} (h : j ≠ k) (a b : K) : single i j a * single k l b = (0 : Mat n K) :=
  single_mul_single_of_ne _ _ _ _ h _

def el (i j : Fin n) (h : i ≠ j) (a : K) : GL (Fin n) K :=
  ⟨1 + single i j a, 1 + single i j (-a), by
    have o : single i j a * single i j (-a) = (0 : Mat n K) := s0 h.symm _ _
    rw [add_mul, mul_add, mul_add, o, single_neg']; simp, by
    have o : single i j (-a) * single i j a = (0 : Mat n K) := s0 h.symm _ _
    rw [add_mul, mul_add, mul_add, o, single_neg']; simp⟩

lemma transvection_unit_val (i j : Fin n) (h : i ≠ j) (a : K) : (el i j h a).val = 1 + single i j a := rfl
def pg (n : ℕ) [NeZero n] (K : Type) [Field K] (ho : Odd n) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (CyclicShiftMatrix₂ n K) (by rw [det_cyclicShiftMatrix n ho]; exact one_ne_zero)

end el

section sl
variable (n p : ℕ) (K : Type) [Field K] [Fact p.Prime] [CharP K p]

def PrimeFieldSpecialLinear : Subgroup (GL (Fin n) K) where
  carrier := {g | C.Fix (p ^ 1) g.val ∧ g.val.det = 1}
  one_mem' := ⟨by simpa using fix_one (p := p) (f := 1), by simp⟩
  mul_mem' := fun {a b} ha hb => ⟨by simpa using fix_mul ha.1 hb.1, by simp [ha.2, hb.2]⟩
  inv_mem' := fun {a} ha => ⟨fix_inv a ha.1, by
    have h1 : a⁻¹.val.det * a.val.det = 1 := by rw [← Matrix.det_mul]; simp
    rwa [ha.2, mul_one] at h1⟩

variable {n p K}

theorem gen (hn : 2 ≤ n) (M : Subgroup (GL (Fin n) K))
    (hM : ∀ i j (h : i ≠ j) (a : K), a ^ (p ^ 1) = a → el i j h a ∈ M) : PrimeFieldSpecialLinear n p K ≤ M := by
  let F := (iterateFrobenius K p 1).eqLocusField (RingHom.id K)
  have fm : ∀ a : F, (a : K) ^ (p ^ 1) = a := fun a => a.2
  intro g hg
  let Mx : Matrix (Fin n) (Fin n) F := fun i j => ⟨g.val i j, hg.1 i j⟩
  have dM : Mx.det = 1 := F.subtype.injective (by
    rw [F.subtype.map_det, map_one]
    exact hg.2)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  let P : SpecialLinearGroup (Fin n) F → Prop := fun A => ∃ z ∈ M, z.val = A.1.map F.subtype
  have mu : ∀ A B, P A → P B → P (A * B) := fun A B ⟨a, ha, e⟩ ⟨b, hb, e'⟩ =>
    ⟨a * b, mul_mem ha hb, by
      change _ = (A.1 * B.1).map F.subtype
      rw [Matrix.map_mul, ← e, ← e']; rfl⟩
  have tv : ∀ (i j : Fin n) (hij : i ≠ j) (a : F), P (SpecialLinearGroup.transvection hij a) := by
    intro i j hij a
    refine ⟨el i j hij (a : K), hM i j hij _ (fm a), ?_⟩
    simp only [transvection_unit_val, SpecialLinearGroup.transvection_coe, Matrix.map_add, map_add,
      Matrix.map_single, map_zero, map_one, Matrix.map_one, implies_true]; rfl
  obtain ⟨z, hz, e⟩ := SpecialLinearGroup.diagonal_transvection_induction' P ⟨Mx, dM⟩
    (fun i j hij c hc => by
      rw [LarsenPinkRootElements.TransvectionGeneration₂.diag_eq]
      exact mu _ _ (mu _ _ (mu _ _ (tv ..) (tv ..)) (tv ..)) (mu _ _ (mu _ _ (tv ..) (tv ..)) (tv ..)))
    tv mu
  rwa [show g = z from Units.ext e.symm]

end sl
end DworkFamily.F.Fr
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix

noncomputable section
namespace DworkFamily.F.Fr
open PolarisedDeformation DworkFamily DworkFamily.R

section fam
variable {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp}

lemma zeroFibre_rootOfUnity_entries (Fp : Fam N n u p jp Jp) {e : ZMod N}
    (he : ∀ z : Qb, z ^ N = 1 → (gn (Fp.V0 1 z)).val = diagonal fun i : Fin n => jp z ^ (e * (u : ZMod N) ^ i.val).val)
    {w : Qb} (hw : w ^ N = 1) (i k : Fin n) :
    (((Fp.V0 1 w).val i k : Ol p) : Ql p) = if i = k then jp w ^ (e * (u : ZMod N) ^ i.val).val else 0 := by
  have := congrFun (congrFun (he w hw) i) k
  simpa [gn, diagonal_apply] using this

lemma root_res (hN : 0 < N) (hpN : ¬ p ∣ N) (x : Ol p) (h : x ^ N = 1) (hr : IsLocalRing.residue (Ol p) x = 1) : x = 1 := by
  by_contra hx
  have hc : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have hs : ∑ t ∈ Finset.range N, x ^ t = 0 := by
    have := mul_neg_geom_sum x N
    rw [h, sub_self] at this
    have h1 : (1 - x) ≠ 0 := fun e => hx (sub_eq_zero.1 e).symm
    exact (mul_eq_zero.1 this).resolve_left h1
  have h2 := congrArg (IsLocalRing.residue (Ol p)) hs
  simp only [map_sum, map_pow, hr, one_pow, map_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  exact hpN ((CharP.cast_eq_zero_iff (kl p) p N).1 h2)

end fam
end DworkFamily.F.Fr
end
end
