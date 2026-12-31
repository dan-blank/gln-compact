import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Defs
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Telescoping
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Telescoping
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {K : Type} [Field K] {A : AbsoluteValue K ℝ} {n : ℕ}

def EntriesBoundedBy₂ (A : AbsoluteValue K ℝ) {m k : Type} (M : Matrix m k K) (x : ℝ) : Prop := ∀ i j, A (M i j) ≤ x

theorem nonarchimedean_sum_le (hA : IsNonarchimedean A) {ι : Type} (s : Finset ι) (f : ι → K) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, A (f i) ≤ C) : A (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))
theorem EntriesBoundedBy₂.mul (hA : IsNonarchimedean A) {m k l : Type} [Fintype k] {M : Matrix m k K}
    {N : Matrix k l K} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : EntriesBoundedBy₂ A M x) (hN : EntriesBoundedBy₂ A N y) :
    EntriesBoundedBy₂ A (M * N) (x * y) := fun i j => by
  rw [mul_apply]
  refine nonarchimedean_sum_le hA _ _ (by positivity) fun t _ => ?_
  rw [map_mul]; exact mul_le_mul (hM _ _) (hN _ _) (A.nonneg _) hx
theorem EntriesBoundedBy₂.entries_le_one_mul (hA : IsNonarchimedean A) {m k l : Type} [Fintype k] {M : Matrix m k K}
    {N : Matrix k l K} (hM : EntriesBoundedBy₂ A M 1) (hN : EntriesBoundedBy₂ A N 1) : EntriesBoundedBy₂ A (M * N) 1 := by
  simpa using hM.mul hA zero_le_one zero_le_one hN
theorem EntriesBoundedBy₂.add (hA : IsNonarchimedean A) {m k : Type} {M N : Matrix m k K} {x : ℝ}
    (hM : EntriesBoundedBy₂ A M x) (hN : EntriesBoundedBy₂ A N x) : EntriesBoundedBy₂ A (M + N) x := fun i j =>
  (hA _ _).trans (max_le (hM i j) (hN i j))
theorem EntriesBoundedBy₂.neg {m k : Type} {M : Matrix m k K} {x : ℝ} (hM : EntriesBoundedBy₂ A M x) : EntriesBoundedBy₂ A (-M) x :=
  fun i j => by simpa using hM i j
theorem EntriesBoundedBy₂.tr {m k : Type} {M : Matrix m k K} {x : ℝ} (hM : EntriesBoundedBy₂ A M x) : EntriesBoundedBy₂ A Mᵀ x :=
  fun i j => hM j i
theorem EntriesBoundedBy₂.mono {m k : Type} {M : Matrix m k K} {x y : ℝ} (hM : EntriesBoundedBy₂ A M x) (h : x ≤ y) : EntriesBoundedBy₂ A M y :=
  fun i j => (hM i j).trans h
theorem EntriesBoundedBy₂.one {m : Type} [DecidableEq m] : EntriesBoundedBy₂ A (1 : Matrix m m K) 1 := fun i j => by
  rw [one_apply]; split_ifs <;> simp
theorem EntriesBoundedBy₂.det (hA : IsNonarchimedean A) {m : Type} [Fintype m] [DecidableEq m] {M : Matrix m m K}
    {x : ℝ} (hx : 0 ≤ x) (hM : EntriesBoundedBy₂ A M x) : A M.det ≤ x ^ Fintype.card m := by
  rw [det_apply']
  refine nonarchimedean_sum_le hA _ _ (by positivity) fun σ _ => ?_
  have : A (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, this, one_mul, map_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => A.nonneg _) fun i _ => hM _ _

def IsIntegralUnitMatrix (A : AbsoluteValue K ℝ) (κ : Matrix (Fin n) (Fin n) K) : Prop :=
  EntriesBoundedBy₂ A κ 1 ∧ ∃ κ', EntriesBoundedBy₂ A κ' 1 ∧ κ * κ' = 1
theorem IsIntegralUnitMatrix.mul (hA : IsNonarchimedean A) {a b : Matrix (Fin n) (Fin n) K} (ha : IsIntegralUnitMatrix A a)
    (hb : IsIntegralUnitMatrix A b) : IsIntegralUnitMatrix A (a * b) := by
  obtain ⟨h1, a', h2, h3⟩ := ha
  obtain ⟨h4, b', h5, h6⟩ := hb
  exact ⟨h1.entries_le_one_mul hA h4, b' * a', h5.entries_le_one_mul hA h2, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, h6, Matrix.one_mul, h3]⟩

theorem col_step (hA : IsNonarchimedean A) (M : Matrix (Fin n) (Fin n) K) (k : Fin n)
    (h : ∀ i j, k < i → j < i → M i j = 0) :
    ∃ E : Matrix (Fin n) (Fin n) K, IsIntegralUnitMatrix A E ∧ ∀ i j, k ≤ i → j < i → (M * E) i j = 0 := by
  obtain ⟨j0, hj0, hmax⟩ := (Finset.Iic k).exists_max_image (fun j => A (M k j)) ⟨k, by simp⟩
  simp only [Finset.mem_Iic] at hj0 hmax
  let σ := Equiv.swap j0 k
  have hσ : ∀ j, j ≤ k → σ j ≤ k := fun j hj => by
    simp only [σ, Equiv.swap_apply_def]; split_ifs <;> simp [*]
  have hσ' : ∀ j, k < j → σ j = j := fun j hj =>
    Equiv.swap_apply_of_ne_of_ne (hj0.trans_lt hj).ne' hj.ne'
  let P : Matrix (Fin n) (Fin n) K := (1 : Matrix _ _ K).submatrix id σ
  have hP : ∀ X : Matrix (Fin n) (Fin n) K, X * P = X.submatrix id σ := fun X => by
    ext i j; simp [P, mul_apply, one_apply]
  have hPU : IsIntegralUnitMatrix A P := ⟨fun i j => EntriesBoundedBy₂.one _ _, P, fun i j => EntriesBoundedBy₂.one _ _, by
    rw [hP]; ext i j
    exact congrArg ((1 : Matrix (Fin n) (Fin n) K) i) (Equiv.swap_apply_self j0 k j)⟩
  let N : Matrix (Fin n) (Fin n) K := of fun i j =>
    if i = k then (if j < k then M k (σ j) / M k j0 else 0) else 0
  have hN : ∀ (X : Matrix (Fin n) (Fin n) K) i j,
      (X * N) i j = X i k * (if j < k then M k (σ j) / M k j0 else 0) := fun X i j => by
    simp [N, mul_apply]
  have hNb : EntriesBoundedBy₂ A N 1 := fun i j => by
    simp only [N, of_apply]
    split_ifs with h1 h2
    · rw [map_div₀]; exact div_le_one_of_le₀ (hmax _ (hσ j h2.le)) (A.nonneg _)
    · simp
    · simp
  have hNN : N * N = 0 := by ext i j; rw [hN]; simp [N]
  have hU : IsIntegralUnitMatrix A (1 + -N) := ⟨EntriesBoundedBy₂.one.add hA hNb.neg, 1 + N, EntriesBoundedBy₂.one.add hA hNb, by
    simp [add_mul, mul_add, hNN]⟩
  refine ⟨P * (1 + -N), hPU.mul hA hU, fun i j hi hj => ?_⟩
  rw [← Matrix.mul_assoc, hP, Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, Matrix.add_apply,
    Matrix.neg_apply,    hN]
  have hk : σ k = j0 := Equiv.swap_apply_right _ _
  simp only [submatrix_apply, id, hk]
  rcases hi.eq_or_lt with rfl | hi
  · rw [if_pos hj]
    by_cases h0 : M k j0 = 0
    · have := hmax _ (hσ j hj.le)
      rw [h0, map_zero] at this
      rw [h0, A.eq_zero.1 (le_antisymm this (A.nonneg _))]; simp
    · field_simp; simp
  · rw [h i j0 hi (hj0.trans_lt hi), h i (σ j) hi ?_]
    · simp
    · rcases le_or_gt j k with h1 | h1
      · exact (hσ j h1).trans_lt hi
      · rwa [hσ' j h1]

theorem col_all (hA : IsNonarchimedean A) (a : Matrix (Fin n) (Fin n) K) (m : ℕ) :
    ∃ E : Matrix (Fin n) (Fin n) K, IsIntegralUnitMatrix A E ∧ ∀ i j : Fin n, n ≤ i.1 + m → j < i → (a * E) i j = 0 := by
  induction m with
  | zero => exact ⟨1, ⟨EntriesBoundedBy₂.one, 1, EntriesBoundedBy₂.one, by simp⟩, fun i j hi => absurd i.2 (by omega)⟩
  | succ m ih =>
    obtain ⟨E, hE, h⟩ := ih
    by_cases hm : m < n
    · obtain ⟨E', hE', h'⟩ := col_step hA (a * E) ⟨n - 1 - m, by omega⟩ fun i j hi hj =>
        h i j (by have : n - 1 - m < i.1 := hi; omega) hj
      refine ⟨E * E', hE.mul hA hE', fun i j hi hj => ?_⟩
      rw [← Matrix.mul_assoc]
      exact h' i j (show n - 1 - m ≤ i.1 by omega) hj
    · exact ⟨E, hE, fun i j _ hj => h i j (by omega) hj⟩

theorem exists_iwasawa_decomposition_gl (hA : IsNonarchimedean A) (a : Matrix (Fin n) (Fin n) K) (ha : a.det ≠ 0) :
    ∃ (ν : Matrix (Fin n) (Fin n) K) (t : Fin n → K) (κ : GL (Fin n) K), UpperUni ν ∧
      (∀ i, t i ≠ 0) ∧ EntriesBoundedBy₂ A κ.val 1 ∧ EntriesBoundedBy₂ A (κ⁻¹).val 1 ∧ a = ν * diagonal t * κ.val := by
  obtain ⟨E, ⟨h1, E', h2, h3⟩, h⟩ := col_all hA a n
  have h4 : E' * E = 1 := mul_eq_one_comm.1 h3
  have hu : (a * E).BlockTriangular id := fun i j hj => h i j (by omega) hj
  have hd : (a * E).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero ha fun h0 => ?_
    have := congrArg det h3
    simp [h0] at this
  rw [det_of_isUpperTriangular hu, Finset.prod_ne_zero_iff] at hd
  refine ⟨a * E * diagonal fun i => ((a * E) i i)⁻¹, fun i => (a * E) i i, ⟨E', E, h4, h3⟩,
    ⟨fun i => ?_, fun i j hj => ?_⟩, fun i => hd i (by simp), h2, h1, ?_⟩
  · rw [mul_diagonal, mul_inv_cancel₀ (hd i (by simp))]
  · rw [mul_diagonal, hu hj, zero_mul]
  · rw [Matrix.mul_assoc (a * E), diagonal_mul_diagonal]
    have : (fun i => ((a * E) i i)⁻¹ * (a * E) i i) = fun _ => 1 :=
      funext fun i => inv_mul_cancel₀ (hd i (by simp))
    rw [this, diagonal_one, Matrix.mul_one, Matrix.mul_assoc, h3, Matrix.mul_one]
end AdelicSymplecticBasics
end
end
section
open Matrix CellEstimates
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {K : Type} [Field K] {A : AbsoluteValue K ℝ} {n : ℕ}

def wd (A : AbsoluteValue K ℝ) (a : Matrix (Fin n) (Fin n) K) (k : ℕ) : ℝ :=
  ⨆ s : {i : Fin n // k ≤ i.1} → Fin n, A ((rowsFrom a k).submatrix id s).det
end AdelicSymplecticBasics
end
end
section
open Matrix CellEstimates
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {K : Type} [Field K] {A : AbsoluteValue K ℝ} {n : ℕ}

theorem EntriesBoundedBy₂.J : EntriesBoundedBy₂ A (J (Fin n) K) 1 := by
  rintro (i | i) (j | j) <;> simp [Matrix.J, one_apply] <;> split_ifs <;> simp

theorem rows_J {h : Mat n K} (hh : h ∈ Sp n K) :
    h.toRows₂ * J (Fin n) K * h.toRows₂ᵀ = 0 ∧ h.toRows₂ * J (Fin n) K * h.toRows₁ᵀ = 1 := by
  have e := SymplecticGroup.mem_iff.1 hh
  constructor
  · ext i j
    exact congrFun (congrFun e (Sum.inr i)) (Sum.inr j)
  · ext i j
    exact congrFun (congrFun e (Sum.inr i)) (Sum.inl j)

theorem complete_rows (hA : IsNonarchimedean A) (h2 : (2 : K) ≠ 0)
    {R : Matrix (Fin n) (Fin n ⊕ Fin n) K} {N : Matrix (Fin n ⊕ Fin n) (Fin n) K}
    (hR : EntriesBoundedBy₂ A R 1) (hN : EntriesBoundedBy₂ A N 1) (e : R * N = 1) (iso : R * J (Fin n) K * Rᵀ = 0) :
    ∃ k ∈ Sp n K, EntriesBoundedBy₂ A k 1 ∧ k.toRows₂ = R := by
  set U₀ : Matrix (Fin n) (Fin n ⊕ Fin n) K := Nᵀ * J (Fin n) K with hU₀
  have bU : EntriesBoundedBy₂ A U₀ 1 := hN.tr.entries_le_one_mul hA EntriesBoundedBy₂.J
  have e1 : R * J (Fin n) K * U₀ᵀ = 1 := by
    rw [hU₀, transpose_mul, J_transpose, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (J _ _), Matrix.mul_neg, J_squared, neg_neg, Matrix.one_mul, e]
  have tr : ∀ X Y : Matrix (Fin n) (Fin n ⊕ Fin n) K,
      (X * J (Fin n) K * Yᵀ)ᵀ = -(Y * J (Fin n) K * Xᵀ) := fun X Y => by
    simp [transpose_mul, J_transpose, Matrix.mul_assoc]
  have e2 : U₀ * J (Fin n) K * Rᵀ = -1 := by
    have := tr R U₀
    rw [e1, transpose_one] at this
    rw [this, neg_neg]
  have ha := tr U₀ U₀
  have bA : EntriesBoundedBy₂ A (U₀ * J (Fin n) K * U₀ᵀ) 1 := (bU.entries_le_one_mul hA EntriesBoundedBy₂.J).entries_le_one_mul hA bU.tr
  generalize hZ : U₀ * J (Fin n) K * U₀ᵀ = Z at ha bA
  let C : Matrix (Fin n) (Fin n) K := of fun i j => if i < j then -Z i j else 0
  have bC : EntriesBoundedBy₂ A C 1 := fun i j => by
    simp only [C, of_apply]; split_ifs
    · simpa using bA i j
    · simp
  have hC : Z - Cᵀ + C = 0 := by
    ext i j
    have h1 : Z j i = -Z i j := congrFun (congrFun ha i) j
    simp only [C, Matrix.add_apply, Matrix.sub_apply, transpose_apply, of_apply, Matrix.zero_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · have : 2 * Z i i = 0 := by linear_combination h1
      simpa [h2] using this
    · simp [h, h.not_gt, h1]
  have bV : EntriesBoundedBy₂ A (U₀ + C * R) 1 := bU.add hA (bC.entries_le_one_mul hA hR)
  refine ⟨fromRows (U₀ + C * R) R, ?_, ?_, by simp⟩
  · rw [SymplecticGroup.mem_iff, transpose_fromRows, fromRows_mul, fromRows_mul_fromCols]
    have x1 : ∀ X : Matrix (Fin n ⊕ Fin n) (Fin n) K,
        C * R * J (Fin n) K * X = C * (R * J (Fin n) K * X) := fun X => by
      simp only [Matrix.mul_assoc]
    have x2 : ∀ X : Matrix (Fin n) (Fin n ⊕ Fin n) K, X * (Rᵀ * Cᵀ) = X * Rᵀ * Cᵀ := fun X => by
      simp only [Matrix.mul_assoc]
    simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add, x1, x2, e1, e2, iso, hZ]
    conv_rhs => rw [Matrix.J]
    congr 1
    · refine Eq.trans ?_ hC; simp; abel
    · simp
    · simp
  · rintro (i | i) j
    · exact bV i j
    · exact hR i j

theorem exists_iwasawa_decomposition_sp (hA : IsNonarchimedean A) (h2 : (2 : K) ≠ 0) {h : Mat n K} (hh : h ∈ Sp n K) :
    ∃ (x : Mat n K) (t : GL (Fin n) K) (k : Mat n K), MemMaximalUnipotent x ∧ IsDiag' t ∧ k ∈ Sp n K ∧ EntriesBoundedBy₂ A k 1 ∧
      h = x * siegelLeviBlockMatrix t * k := by
  obtain ⟨iso, e⟩ := rows_J hh
  generalize hR : h.toRows₂ = R at iso e
  have : Nonempty (Fin n → Fin n ⊕ Fin n) := ⟨Sum.inl⟩
  obtain ⟨s, hs⟩ := Finite.exists_max fun s : Fin n → Fin n ⊕ Fin n => A (R.submatrix id s).det
  have hd : (R.submatrix id s).det ≠ 0 := fun h0 => by
    have h1 := congrArg det e
    rw [Matrix.mul_assoc, d_det_mul_sum, det_one, Finset.sum_eq_zero fun s' _ => ?_] at h1
    · exact zero_ne_one h1
    · have := hs s'
      rw [h0, map_zero] at this
      rw [A.eq_zero.1 (le_antisymm this (A.nonneg _)), mul_zero]
  set Q := R.submatrix id s with hQ
  have hu : IsUnit Q.det := hd.isUnit
  have bR : EntriesBoundedBy₂ A (Q⁻¹ * R) 1 := fun i c => by
    have h1 : (Q⁻¹ * R) i c = (Q⁻¹ *ᵥ fun l => R l c) i := rfl
    have h3 := congrFun (det_smul_inv_mulVec_eq_cramer Q (fun l => R l c) hu) i
    rw [cramer_apply, Pi.smul_apply, smul_eq_mul, ← h1] at h3
    have h4 : Q.updateCol i (fun l => R l c) = R.submatrix id (Function.update s i c) := by
      ext l j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hQ]
    have h5 := hs (Function.update s i c)
    rw [← h4, ← h3, map_mul] at h5
    exact (mul_le_iff_le_one_right (A.pos hd)).1 h5
  obtain ⟨k, hk, bk, ek⟩ := complete_rows hA h2 bR
    (N := (1 : Mat n K).submatrix id s) (fun i j => EntriesBoundedBy₂.one _ _) (by
      have : R * (1 : Mat n K).submatrix id s = Q := by
        ext i j; simp [mul_apply, one_apply, hQ]
      rw [Matrix.mul_assoc, this, nonsing_inv_mul _ hu]) (by
      rw [transpose_mul, Matrix.mul_assoc Q⁻¹, Matrix.mul_assoc Q⁻¹, ← Matrix.mul_assoc _ Rᵀ, iso]
      simp)
  have hd' : (Qᵀ)⁻¹.det ≠ 0 := by simpa using hd
  obtain ⟨ν, t, κ, hν, ht, b1, b2, ea⟩ := exists_iwasawa_decomposition_gl hA _ hd'
  have dν : ν.det ≠ 0 := fun h0 => hd' (by rw [ea]; simp [h0])
  have dt : (diagonal t).det ≠ 0 := by simpa [Finset.prod_ne_zero_iff] using ht
  let ν' := Matrix.GeneralLinearGroup.mkOfDetNeZero ν dν
  let t' := Matrix.GeneralLinearGroup.mkOfDetNeZero _ dt
  have bm : EntriesBoundedBy₂ A (siegelLeviBlockMatrix κ) 1 := by
    rintro (i | i) (j | j)
    · exact b1 i j
    · simp [siegelLeviBlockMatrix]
    · simp [siegelLeviBlockMatrix]
    · exact b2 j i
  obtain ⟨x, hx, ex⟩ := borel_of_rows hh (mul_mem (mM_mem_symplectic κ) hk) ν' t' hν (by
    rw [lowerRows_siegelLeviMatrix_mul, ek, hR, ← Matrix.mul_assoc, ← transpose_mul, ← Units.val_mul,
      ← _root_.mul_inv_rev, coe_units_inv]
    have : (ν' * t' * κ).val = (Qᵀ)⁻¹ := ea.symm
    rw [this, nonsing_inv_nonsing_inv _ (by simpa using hu), transpose_transpose,
      mul_nonsing_inv_cancel_left _ _ hu])
  exact ⟨x, t', _, hx, fun i j hij => diagonal_apply_ne _ hij, mul_mem (mM_mem_symplectic κ) hk,
    bm.entries_le_one_mul hA bk, ex⟩
end AdelicSymplecticBasics
end
end
