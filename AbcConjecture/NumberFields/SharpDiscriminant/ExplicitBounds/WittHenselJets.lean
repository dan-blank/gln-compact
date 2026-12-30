module

public import AbcConjecture.NumberFields.SharpDiscriminant.ExplicitBounds.WittHensel

@[expose] public section

open Polynomial

namespace AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc

section Weights

open MvPolynomial

variable (p : ℕ) [Fact p.Prime]

theorem isWeightedHomogeneous_of_bind₁_wittPolynomial {σ : Type} (w : σ → ℕ) (e : ℕ)
    (F R : ℕ → MvPolynomial σ ℤ) (hF : ∀ n, bind₁ F (wittPolynomial p ℤ n) = R n)
    (hR : ∀ n, IsWeightedHomogeneous w (R n) (e * p ^ n)) (n : ℕ) :
    IsWeightedHomogeneous w (F n) (e * p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hsum : bind₁ F (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ F), bind₁_X_right]
  rw [hF, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hsum
  have hlow : IsWeightedHomogeneous w (∑ i ∈ Finset.range n, MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i)) (e * p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul ((ih i hi').pow (p ^ (n - i)))
    convert h using 1
    rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi'.le]
  have heq : MvPolynomial.C ((p : ℤ) ^ n) * F n = R n - ∑ i ∈ Finset.range n, MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [hsum]
    ring
  have htop : MvPolynomial.C ((p : ℤ) ^ n) * F n ∈ weightedHomogeneousSubmodule ℤ w (e * p ^ n) := by
    rw [heq]
    exact Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr (hR n))
      ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr hlow)
  intro m hm
  apply (mem_weightedHomogeneousSubmodule ℤ w _ _).mp htop
  rw [MvPolynomial.coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

def pairWeight (δ ε : ℕ) : Fin 2 × ℕ → ℕ := fun x => (if x.1 = 0 then δ else ε) * p ^ x.2

omit [Fact p.Prime] in
theorem isWeightedHomogeneous_rename_wittPolynomial (δ ε : ℕ) (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (pairWeight p δ ε) (rename (Prod.mk b) (wittPolynomial p ℤ n))
      ((if b = 0 then δ else ε) * p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, rename_C, map_pow (rename (Prod.mk b)), rename_X]
  have h := (isWeightedHomogeneous_C (pairWeight p δ ε) ((p : ℤ) ^ i)).mul
    ((isWeightedHomogeneous_X ℤ (pairWeight p δ ε) (b, i)).pow (p ^ (n - i)))
  convert h using 1
  simp only [pairWeight]
  rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi']

theorem wittAdd_isWeightedHomogeneous (δ n : ℕ) :
    IsWeightedHomogeneous (pairWeight p δ δ) (WittVector.wittAdd p n) (δ * p ^ n) := by
  refine isWeightedHomogeneous_of_bind₁_wittPolynomial p (pairWeight p δ δ) δ (WittVector.wittAdd p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) + rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 + X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_add, bind₁_X_right, bind₁_X_right]
  · have h0 := isWeightedHomogeneous_rename_wittPolynomial p δ δ 0 n
    have h1 := isWeightedHomogeneous_rename_wittPolynomial p δ δ 1 n
    rw [ite_self] at h0 h1
    exact h0.add h1

theorem wittMul_isWeightedHomogeneous (δ ε n : ℕ) :
    IsWeightedHomogeneous (pairWeight p δ ε) (WittVector.wittMul p n) ((δ + ε) * p ^ n) := by
  refine isWeightedHomogeneous_of_bind₁_wittPolynomial p (pairWeight p δ ε) (δ + ε) (WittVector.wittMul p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 * X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_mul, bind₁_X_right, bind₁_X_right]
  · have h0 := isWeightedHomogeneous_rename_wittPolynomial p δ ε 0 n
    have h1 := isWeightedHomogeneous_rename_wittPolynomial p δ ε 1 n
    rw [if_pos rfl] at h0
    rw [if_neg (by decide)] at h1
    rw [add_mul]
    exact h0.mul h1

theorem totalDegree_aeval_le {τ σ k : Type} [CommRing k] (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ k)
    (w : τ → ℕ) {D : ℕ} (hF : IsWeightedHomogeneous w F D) (hf : ∀ v, (f v).totalDegree ≤ w v) :
    (aeval f F).totalDegree ≤ D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [eq_intCast, ← map_intCast (C : k →+* MvPolynomial σ k), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i * w i :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = D := by
        rw [← hF (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
        simp only [smul_eq_mul]

variable {p} {σ k : Type} [CommRing k]

def JetSizeLe (δ : ℕ) (x : WittVector p (MvPolynomial σ k)) : Prop := ∀ i, (x.coeff i).totalDegree ≤ δ * p ^ i

omit [Fact p.Prime] in
theorem JetSizeLe.mono {δ δ' : ℕ} {x : WittVector p (MvPolynomial σ k)} (h : JetSizeLe δ x) (hδ : δ ≤ δ') :
    JetSizeLe δ' x :=
  fun i => (h i).trans (Nat.mul_le_mul_right _ hδ)

theorem JetSizeLe.add {δ : ℕ} {x y : WittVector p (MvPolynomial σ k)} (hx : JetSizeLe δ x) (hy : JetSizeLe δ y) :
    JetSizeLe δ (x + y) := by
  intro i
  rw [WittVector.add_coeff]
  refine totalDegree_aeval_le _ _ (pairWeight p δ δ) (wittAdd_isWeightedHomogeneous p δ i) ?_
  rintro ⟨b, l⟩
  fin_cases b
  · simpa [pairWeight] using hx l
  · simpa [pairWeight] using hy l

theorem JetSizeLe.mul {δ ε : ℕ} {x y : WittVector p (MvPolynomial σ k)} (hx : JetSizeLe δ x) (hy : JetSizeLe ε y) :
    JetSizeLe (δ + ε) (x * y) := by
  intro i
  rw [WittVector.mul_coeff]
  refine totalDegree_aeval_le _ _ (pairWeight p δ ε) (wittMul_isWeightedHomogeneous p δ ε i) ?_
  rintro ⟨b, l⟩
  fin_cases b
  · simpa [pairWeight] using hx l
  · simpa [pairWeight] using hy l

theorem jetSizeLe_one : JetSizeLe 0 (1 : WittVector p (MvPolynomial σ k)) := by
  intro i
  cases i with
  | zero => simp [WittVector.one_coeff_zero]
  | succ i => simp

theorem JetSizeLe.pow {δ : ℕ} {x : WittVector p (MvPolynomial σ k)} (hx : JetSizeLe δ x) (m : ℕ) :
    JetSizeLe (m * δ) (x ^ m) := by
  induction m with
  | zero => simpa using jetSizeLe_one
  | succ m ih =>
    rw [pow_succ, add_mul, one_mul]
    exact ih.mul hx

end Weights


end AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc
