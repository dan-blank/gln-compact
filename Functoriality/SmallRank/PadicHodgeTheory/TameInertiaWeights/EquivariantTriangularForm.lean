import Mathlib
section

open scoped MatrixGroups Matrix
open Matrix

namespace LarsenPink.TameInertiaTriangularForm
variable {K E k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedField E] [NormedAlgebra K E] [IsUltrametricDist E] [FiniteDimensional K E] [IsGalois K E]
  [Field k] {m : ℕ}

omit [IsUltrametricDist E] [IsGalois K E] in
theorem iso (γ : E ≃ₐ[K] E) (x : E) : ‖γ x‖ = ‖x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm K, NormedAlgebra.norm_eq_spectralNorm K]
  exact (spectralNorm_eq_of_equiv γ x).symm

structure Cst (c : k →+* K) (E : Type) [NormedField E] [NormedAlgebra K E] : Prop where
  one : ∀ a, a ≠ 0 → ‖c a‖ = 1
  res : ∀ x : E, ‖x‖ ≤ 1 → ∃ a, ‖x - algebraMap K E (c a)‖ < 1

omit [IsGalois K E] in
theorem Cst.sub {c : k →+* K} (h : Cst c E) (γ : E ≃ₐ[K] E) {x : E} (hx : ‖x‖ ≤ 1) : ‖γ x - x‖ < 1 := by
  obtain ⟨a, ha⟩ := h.res x hx
  have : γ x - x = γ (x - algebraMap K E (c a)) + -(x - algebraMap K E (c a)) := by simp
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (by rw [iso, norm_neg]; simpa using ha)

def Int (M : GL (Fin m) K) : Prop := (∀ a b, ‖M.val a b‖ ≤ 1) ∧ ∀ a b, ‖M⁻¹.val a b‖ ≤ 1

theorem mul_le {F : Type} [NormedField F] [IsUltrametricDist F] {M N : Matrix (Fin m) (Fin m) F}
    (h : ∀ a b, ‖M a b‖ ≤ 1) (h' : ∀ a b, ‖N a b‖ ≤ 1) (a b : Fin m) : ‖(M * N) a b‖ ≤ 1 := by
  rw [mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
    rw [norm_mul]; exact mul_le_one₀ (h _ _) (norm_nonneg _) (h' _ _)

omit [CompleteSpace K] in
theorem Int.mul {M N : GL (Fin m) K} (h : Int M) (h' : Int N) : Int (M * N) :=
  ⟨mul_le h.1 h'.1, by rw [_root_.mul_inv_rev]; exact mul_le h'.2 h.2⟩

def Up {F : Type} [Zero F] (n : ℕ) (T : Matrix (Fin m) (Fin m) F) : Prop :=
  ∀ a b : Fin m, b.val < n → b < a → T a b = 0

def col {F : Type} [Field F] (j : Fin m) (w : Fin m → F) (h : w j = 1) : GL (Fin m) F :=
  ⟨1 + vecMulVec (w - Pi.single j 1) (Pi.single j 1), 1 - vecMulVec (w - Pi.single j 1) (Pi.single j 1),
    by simp [add_mul, mul_sub, vecMulVec_mul_vecMulVec, h],
    by simp [sub_mul, mul_add, vecMulVec_mul_vecMulVec, h]⟩

def sw {F : Type} [Field F] (i j : Fin m) : GL (Fin m) F :=
  ⟨swap F i j, swap F i j, swap_mul_self i j, swap_mul_self i j⟩

theorem row_step {n : Fin m} {T : Matrix (Fin m) (Fin m) E} (hT : Up n T)
    (h : ∀ γ : E ≃ₐ[K] E, ∃ χ : E, ∀ a, n ≤ a → γ (T a n) = χ * T a n) :
    ∃ M : GL (Fin m) K, Int M ∧ Up (n + 1) (M.val.map (algebraMap K E) * T) := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (n ≤ ·)) (fun a => ‖T a n‖)
    ⟨n, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmax
  by_cases h0 : T j n = 0
  · refine ⟨1, ⟨fun a b => ?_, fun a b => ?_⟩, fun a b hb hab => ?_⟩
    · simp only [Units.val_one, one_apply]; split_ifs <;> simp
    · simp only [inv_one, Units.val_one, one_apply]; split_ifs <;> simp
    · simp only [Units.val_one, map_zero, map_one, Matrix.map_one, one_mul]
      rcases (Nat.lt_succ_iff.1 hb).eq_or_lt with e | e
      · obtain rfl : b = n := Fin.ext e
        simpa [h0] using hmax a hab.le
      · exact hT a b e hab
  have : ∀ a, ∃ w : K, algebraMap K E w = if n ≤ a then T a n / T j n else 0 := fun a => by
    split_ifs with ha
    · refine (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun γ => ?_
      obtain ⟨χ, hχ⟩ := h γ
      have : χ ≠ 0 := by rintro rfl; exact h0 (by simpa using hχ j hj)
      rw [map_div₀, hχ a ha, hχ j hj, mul_div_mul_left _ _ this]
    · exact ⟨0, map_zero _⟩
  choose w hw using this
  have w1 : w j = 1 := (algebraMap K E).injective (by simp [hw, hj, h0])
  have w2 : ∀ a, ‖w a‖ ≤ 1 := fun a => by
    rw [← norm_algebraMap' E, hw]; split_ifs with ha
    · rw [norm_div]; exact div_le_one_of_le₀ (hmax a ha) (norm_nonneg _)
    · simp
  have w3 : ∀ a b, ‖vecMulVec (w - Pi.single j 1) (Pi.single j (1 : K)) a b‖ ≤ 1 := fun a b => by
    by_cases e : a = j <;> by_cases e' : b = j <;> simp [vecMulVec_apply, e, e', w1, w2]
  have o1 : ∀ a b : Fin m, ‖(1 : Matrix _ _ K) a b‖ ≤ 1 := fun a b => by
    rw [one_apply]; split_ifs <;> simp
  have s1 : ∀ a b, ‖swap K n j a b‖ ≤ 1 := fun a b => by
    simp only [swap, PEquiv.toMatrix_apply]; split_ifs <;> simp
  refine ⟨sw n j * (col j w w1)⁻¹, Int.mul ⟨s1, s1⟩ ⟨fun a b => ?_, fun a b => ?_⟩, fun a b hb hab => ?_⟩
  · change ‖(1 : Matrix _ _ K) a b - _‖ ≤ 1
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (o1 a b) ((norm_neg _).trans_le (w3 a b)))
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (o1 a b) (w3 a b))
  · have e1 : ∀ a b, (((col j w w1)⁻¹.val.map (algebraMap K E)) * T) a b =
        T a b - algebraMap K E (w a - Pi.single (M := fun _ => K) j 1 a) * T j b := fun a b => by
      change (((1 : Matrix (Fin m) (Fin m) K) - vecMulVec (w - Pi.single j 1) (Pi.single j 1)).map
        (algebraMap K E) * T : Matrix (Fin m) (Fin m) E) a b = _
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), sub_mul, one_mul,
        Matrix.sub_apply, mul_apply, Finset.sum_eq_single j] <;> simp +contextual [vecMulVec_apply]
    have e2 : (sw n j : GL _ K).val.map (algebraMap K E) = swap E n j := map_swap _ _ _
    rw [Units.val_mul, Matrix.map_mul, mul_assoc, e2]
    have e3 : ∀ Z : Matrix (Fin m) (Fin m) E, (swap E n j * Z) a b = Z (Equiv.swap n j a) b := fun Z => by
      rw [swap, PEquiv.toMatrix_toPEquiv_mul]; rfl
    rw [e3, e1]
    rcases (Nat.lt_succ_iff.1 hb).eq_or_lt with e | e
    · obtain rfl : b = n := Fin.ext e
      have h1 : Equiv.swap b j a ≠ j := fun x => hab.ne' (by simpa [Equiv.swap_apply_eq_iff] using x)
      have h2 : b ≤ Equiv.swap b j a := by
        rw [Equiv.swap_apply_def]; split_ifs <;> [exact hj; exact le_rfl; exact hab.le]
      simp [h1, hw, h2, h0]
    · have e : b < n := e
      rw [hT j b e (e.trans_le hj), hT _ b e, mul_zero, sub_zero]
      rw [Equiv.swap_apply_def]; split_ifs <;> [exact e.trans_le hj; exact e; exact hab]

omit [CompleteSpace K] [IsUltrametricDist K] [IsUltrametricDist E] [FiniteDimensional K E] [IsGalois K E] in
theorem map_fix (γ : E ≃ₐ[K] E) (M : Matrix (Fin m) (Fin m) K) (T : Matrix (Fin m) (Fin m) E) :
    (M.map (algebraMap K E) * T).map γ = M.map (algebraMap K E) * T.map γ := by
  rw [Matrix.map_mul]; congr 1; ext; simp

theorem iwasawa {T : Matrix (Fin m) (Fin m) E}
    (h : ∀ γ : E ≃ₐ[K] E, ∃ U, Up m U ∧ T.map γ = T * U) (n : ℕ) (hn : n ≤ m) :
    ∃ M : GL (Fin m) K, Int M ∧ Up n (M.val.map (algebraMap K E) * T) := by
  induction n with
  | zero =>
    refine ⟨1, ⟨fun a b => ?_, fun a b => ?_⟩, fun _ _ h => by simp at h⟩ <;>
      simp only [inv_one, Units.val_one, one_apply] <;> split_ifs <;> simp
  | succ n ih =>
    obtain ⟨M, h1, h2⟩ := ih (by omega)
    obtain ⟨M', h3, h4⟩ := row_step (K := K) (n := ⟨n, hn⟩) h2 fun γ => by
      obtain ⟨U, u1, u2⟩ := h γ
      refine ⟨U ⟨n, hn⟩ ⟨n, hn⟩, fun a ha => ?_⟩
      have := congrFun (congrFun (map_fix γ M.val T) a) ⟨n, hn⟩
      rw [map_apply, u2, ← mul_assoc, mul_apply (N := U), Finset.sum_eq_single ⟨n, hn⟩, mul_comm] at this
      · exact this
      · intro b _ hb
        rcases lt_or_gt_of_ne hb with e | e
        · rw [h2 a b e (e.trans_le ha), zero_mul]
        · rw [u1 b ⟨n, hn⟩ hn e, mul_zero]
      · simp
    exact ⟨M' * M, h3.mul h1, by rwa [Units.val_mul, Matrix.map_mul, mul_assoc]⟩

end LarsenPink.TameInertiaTriangularForm
end
section

open scoped MatrixGroups Matrix
open Matrix

namespace LarsenPink.TameInertiaTriangularForm
variable {K E k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedField E] [NormedAlgebra K E] [IsUltrametricDist E] [FiniteDimensional K E] [IsGalois K E]
  [Field k] {m : ℕ} {c : k →+* K}

omit [IsGalois K E] in
theorem eigen (h : Cst c E) {n : Fin m} {T : Matrix (Fin m) (Fin m) E} (hT : Up n T) (hd : T.det ≠ 0)
    (hU : ∀ γ : E ≃ₐ[K] E, ∃ U : Matrix (Fin m) (Fin m) k,
      T.map γ = T * U.map ((algebraMap K E).comp c)) :
    ∃ (x : Fin m → k) (j : Fin m), n ≤ j ∧ x j = 1 ∧ (∀ b, b < n → x b = 0) ∧ ∀ γ : E ≃ₐ[K] E, ∃ χ : E,
      ∀ a, n ≤ a → γ ((T *ᵥ ((algebraMap K E).comp c ∘ x)) a) =
        χ * (T *ᵥ ((algebraMap K E).comp c ∘ x)) a := by
  classical
  set c' := (algebraMap K E).comp c with hc'
  have nc : ∀ a, ‖c' a‖ ≤ 1 := fun a => by
    by_cases e : a = 0
    · simp [e]
    · simp [hc', h.one a e]
  let τ : (Fin m → k) → Fin m → E := fun x a => if n ≤ a then (T *ᵥ (c' ∘ x)) a else 0
  have t1 : ∀ x y, τ (x + y) = τ x + τ y := fun x y => funext fun a => by
    simp only [τ, Pi.add_apply]; split_ifs <;> simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  have t2 : ∀ (s : k) x, τ (s • x) = c' s • τ x := fun s x => funext fun a => by
    simp only [τ, Pi.smul_apply]; split_ifs <;> simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have t3 : ∀ x, τ x = 0 → ∀ a, n ≤ a → x a = 0 := fun x hx a ha => by
    have bt : T.BlockTriangular fun i => if i < n then 0 else 1 := fun i j hij => by
      by_cases e : j < n
      · by_cases e' : i < n
        · simp [e, e'] at hij
        · exact hT i j e (e.trans_le (not_lt.1 e'))
      · simp only [e, if_false] at hij; split_ifs at hij <;> omega
    let _ := T.invertibleOfIsUnitDet (Ne.isUnit hd)
    have bi := blockTriangular_inv_of_blockTriangular bt
    have : (c' ∘ x) a = (T⁻¹ *ᵥ (T *ᵥ (c' ∘ x))) a := by
      rw [mulVec_mulVec, inv_mul_of_invertible, one_mulVec]
    refine (map_eq_zero c').1 (this.trans ?_)
    rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases e : j < n
    · rw [bi (by simp [e, not_lt.2 ha]), zero_mul]
    · have := congrFun hx j
      simp only [τ, not_lt.1 e, if_true, Pi.zero_apply] at this
      rw [this, mul_zero]
  let Wr : ℝ → Submodule k (Fin m → k) := fun r =>
    { carrier := {x | ∀ a, ‖τ x a‖ ≤ max r 0}
      zero_mem' := fun a => by simp [τ]
      add_mem' := fun {x y} a b i => by
        rw [t1]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a i) (b i))
      smul_mem' := fun s x a i => by
        rw [t2, Pi.smul_apply, smul_eq_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (nc s)).trans (a i) }
  have ne : ∃ x, τ x ≠ 0 := ⟨Pi.single n 1, fun e => by simpa using t3 _ e n le_rfl⟩
  obtain ⟨x, hx, hmin⟩ := (measure fun x => Module.finrank k (Wr ‖τ x‖)).wf.has_min {x | τ x ≠ 0} ne
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun a => ‖τ x a‖) ⟨n, by simp⟩
  have ti : ‖τ x‖ = ‖τ x i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => hi a (by simp)) (norm_le_pi_norm _ _)
  have t0 : τ x i ≠ 0 := fun e => hx (by rwa [e, norm_zero, norm_eq_zero] at ti)
  have key : ∀ y, (∀ a, ‖τ y a‖ < ‖τ x i‖) → τ y = 0 := fun y hy => by
    by_contra h0
    have lt : ‖τ y‖ < ‖τ x i‖ := (pi_norm_lt_iff (norm_pos_iff.2 t0)).2 hy
    refine hmin y h0 (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun z hz a =>
      (hz a).trans (max_le_max_right _ (ti ▸ lt.le))) fun e => ?_))
    have : x ∈ Wr ‖τ y‖ := e ▸ fun a => (norm_le_pi_norm _ a).trans (le_max_left _ _)
    have := this i
    rw [max_eq_left (norm_nonneg _)] at this
    exact lt.not_ge this
  have eig : ∀ γ : E ≃ₐ[K] E, ∃ χ : E, ∀ a, γ (τ x a) = χ * τ x a := fun γ => by
    obtain ⟨U, hU⟩ := hU γ
    have g1 : ∀ a, γ (τ x a) = τ (U *ᵥ x) a := fun a => by
      simp only [τ]; split_ifs
      · rw [show c' ∘ (U *ᵥ x) = U.map c' *ᵥ (c' ∘ x) from funext (RingHom.map_mulVec c' U x),
          mulVec_mulVec, ← hU]
        simp [mulVec, dotProduct, hc']
      · simp
    obtain ⟨χ, hχ⟩ := h.res (γ (τ x i) / τ x i) (by rw [norm_div, iso, div_self (norm_ne_zero_iff.2 t0)])
    refine ⟨c' χ, fun a => ?_⟩
    have := key (U *ᵥ x + (-χ) • x) fun a => by
      have w : ‖τ x a / τ x i‖ ≤ 1 := by
        rw [norm_div]; exact div_le_one_of_le₀ (hi a (by simp)) (norm_nonneg _)
      have : (τ (U *ᵥ x) + c' (-χ) • τ x) a = τ x i * ((γ (τ x i) / τ x i - c' χ) * (τ x a / τ x i)) +
          γ (τ x i) * (γ (τ x a / τ x i) - τ x a / τ x i) := by
        have := (map_ne_zero γ).2 t0
        rw [Pi.add_apply, ← g1, map_div₀]; simp only [Pi.smul_apply, smul_eq_mul, map_neg]
        field_simp; ring
      rw [t1, t2, this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
      · refine mul_lt_of_lt_one_right (norm_pos_iff.2 t0) ?_
        rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hχ w
      · rw [iso]; exact mul_lt_of_lt_one_right (norm_pos_iff.2 t0) (h.sub γ w)
    have := congrFun this a
    rw [t1, t2, Pi.add_apply, ← g1] at this
    simpa [add_neg_eq_zero] using this
  let x' : Fin m → k := fun b => if n ≤ b then x b else 0
  have t4 : τ x' = τ x := funext fun a => by
    simp only [τ]; split_ifs with ha
    · rw [mulVec, mulVec, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases e : n ≤ b
      · simp [x', e]
      · simp [hT a b (not_le.1 e) ((not_le.1 e).trans_le ha)]
    · rfl
  obtain ⟨j, hj⟩ : ∃ j, x' j ≠ 0 := by
    by_contra e; push Not at e
    exact hx (by rw [← t4, funext e]; exact funext fun a => by simp [τ, mulVec, dotProduct])
  refine ⟨(x' j)⁻¹ • x', j, by by_contra e; simp [x', e] at hj, by simp [hj],
    fun b hb => by simp [x', not_le.2 hb], fun γ => (eig γ).imp fun χ hχ a ha => ?_⟩
  have := congrFun (t2 (x' j)⁻¹ x') a
  rw [t4] at this
  simp only [τ, ha, if_true] at this
  rw [this, Pi.smul_apply, smul_eq_mul, map_mul]
  erw [hχ a]
  rw [show γ (c' (x' j)⁻¹) = c' (x' j)⁻¹ from γ.commutes _]; ring

theorem flag (h : Cst c E) (Y : GL (Fin m) E) (R : (E ≃ₐ[K] E) → Matrix (Fin m) (Fin m) k)
    (hR : ∀ γ : E ≃ₐ[K] E, Y.val.map γ = Y.val * (R γ).map ((algebraMap K E).comp c)) :
    ∃ X : GL (Fin m) k, ∀ γ, Up m (X⁻¹.val * R γ * X.val) := by
  set c' := (algebraMap K E).comp c with hc'
  have eq : ∀ (X : GL (Fin m) k) (M : GL (Fin m) K) (γ : E ≃ₐ[K] E),
      (M.val.map (algebraMap K E) * (Y.val * X.val.map c')).map γ =
      M.val.map (algebraMap K E) * (Y.val * X.val.map c') * (X⁻¹.val * R γ * X.val).map c' := by
    intro X M γ
    rw [map_fix, Matrix.map_mul, hR, show (X.val.map c').map γ = X.val.map c' by ext; simp [hc'],
      mul_assoc, mul_assoc, mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul]
    simp [← mul_assoc]
  have dt : ∀ (X : GL (Fin m) k) (M : GL (Fin m) K),
      (M.val.map (algebraMap K E) * (Y.val * X.val.map c')).det ≠ 0 := fun X M =>
    (GeneralLinearGroup.map (algebraMap K E) M * (Y * GeneralLinearGroup.map c' X)).det_ne_zero
  have : ∀ n ≤ m, ∃ (X : GL (Fin m) k) (M : GL (Fin m) K),
      Up n (M.val.map (algebraMap K E) * (Y.val * X.val.map c')) := fun n hn => by
    induction n with
    | zero => exact ⟨1, 1, fun _ _ h => by simp at h⟩
    | succ n ih =>
      obtain ⟨X, M, h1⟩ := ih (by omega)
      set T := M.val.map (algebraMap K E) * (Y.val * X.val.map c') with hT
      obtain ⟨x, j, x1, x2, x3, x4⟩ := eigen h (n := ⟨n, hn⟩) h1 (dt X M) fun γ => ⟨_, eq X M γ⟩
      have e1 : ∀ a b, (col j x x2 * sw ⟨n, hn⟩ j).val a b = (col j x x2).val a (Equiv.swap ⟨n, hn⟩ j b) := by
        intro a b
        change ((col j x x2).val * swap k _ j) a b = _
        rw [swap, PEquiv.mul_toMatrix_toPEquiv]; rfl
      obtain ⟨M', -, h2⟩ := row_step (K := K) (n := ⟨n, hn⟩)
        (T := T * (col j x x2 * sw ⟨n, hn⟩ j).val.map c') (fun a b hb hab => by
          have hb : b < ⟨n, hn⟩ := hb
          rw [mul_apply, Finset.sum_eq_single b, h1 a b hb hab, zero_mul]
          · intro z _ hz
            rw [map_apply, e1]
            simp [Equiv.swap_apply_of_ne_of_ne hb.ne (hb.trans_le x1).ne, col, vecMulVec_apply,
              (hb.trans_le x1).ne, hz]
          · simp) fun γ => (x4 γ).imp fun χ hχ a ha => by
          have : (T * (col j x x2 * sw ⟨n, hn⟩ j).val.map c') a ⟨n, hn⟩ = (T *ᵥ (c' ∘ x)) a := by
            rw [mul_apply, mulVec, dotProduct]
            exact Finset.sum_congr rfl fun z _ => by
              rw [map_apply, e1]
              simp [col, vecMulVec_apply, one_apply, Pi.single_apply]
          rw [this]; exact hχ a ha
      refine ⟨X * (col j x x2 * sw ⟨n, hn⟩ j), M' * M, ?_⟩
      simpa only [Units.val_mul, Matrix.map_mul, mul_assoc, hT] using h2
  obtain ⟨X, M, hT⟩ := this m le_rfl
  refine ⟨X, fun γ a b _ hab => (map_eq_zero c').1 ?_⟩
  set T := M.val.map (algebraMap K E) * (Y.val * X.val.map c')
  let _ := T.invertibleOfIsUnitDet (Ne.isUnit (dt X M))
  have bt : T.BlockTriangular id := fun i j hij => hT i j j.2 hij
  have : (X⁻¹.val * R γ * X.val).map c' = T⁻¹ * T.map γ := by
    rw [eq, inv_mul_cancel_left_of_invertible]
  have b2 := (blockTriangular_inv_of_blockTriangular bt).mul
    (show (T.map γ).BlockTriangular id from fun i j hij => by rw [map_apply, bt hij, map_zero])
  rw [← this] at b2
  exact b2 hab

end LarsenPink.TameInertiaTriangularForm
end
section

open scoped MatrixGroups Matrix
open Matrix

namespace LarsenPink.TameInertiaTriangularForm
variable {m : ℕ}

theorem tri_diag {F : Type} [Field F] {P Q T : Matrix (Fin m) (Fin m) F} (hP : Up m P) (hT : Up m T)
    (hd : T.det ≠ 0) (e : P = Q * T) (a : Fin m) : P a a = Q a a * T a a := by
  let _ := T.invertibleOfIsUnitDet (Ne.isUnit hd)
  have bt : T.BlockTriangular id := fun i j hij => hT i j j.2 hij
  have bp : P.BlockTriangular id := fun i j hij => hP i j j.2 hij
  have bq : Q.BlockTriangular id := by
    have := bp.mul (blockTriangular_inv_of_blockTriangular bt)
    rwa [e, mul_inv_cancel_right_of_invertible] at this
  rw [e, mul_apply, Finset.sum_eq_single a _ (by simp)]
  intro b _ hb
  rcases lt_or_gt_of_ne hb with h | h
  · rw [bq h, zero_mul]
  · rw [bt h, mul_zero]

theorem seq_bound {l N : ℕ} (hl : 1 < l) (hN : 0 < N) {r : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : ∀ i, 0 < r i)
    (h1 : ∀ i, r i ^ l ≤ r (i + 1)) (h2 : ∀ i, ρ * r (i + 1) ≤ r i ^ l) (hp : r N = r 0) :
    r 0 ≤ 1 ∧ ρ ≤ r 0 ^ (l - 1) := by
  have lN : 1 < l ^ N := one_lt_pow₀ hl hN.ne'
  have a : ∀ i, r 0 ^ l ^ i ≤ r i := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul]; exact (pow_le_pow_left₀ (pow_pos (h0 0) _).le ih l).trans (h1 i)
  have b : ∀ i, r i ^ (l - 1) / ρ ≤ (r 0 ^ (l - 1) / ρ) ^ l ^ i := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ l i, pow_mul]
      refine le_trans ?_ (pow_le_pow_left₀ (by have := h0 i; positivity) ih l)
      have := pow_le_pow_left₀ (by have := h0 (i + 1); positivity) (h2 i) (l - 1)
      obtain ⟨l, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
      rw [div_pow, ← pow_mul, mul_comm, pow_mul, div_le_div_iff₀ hρ (by positivity)]
      simp only [Nat.add_sub_cancel, mul_pow] at this ⊢
      rw [pow_succ ρ]; nlinarith
  constructor
  · by_contra h
    have := pow_lt_pow_right₀ (not_le.1 h) lN
    have := a N
    rw [pow_one] at *; linarith
  · by_contra h
    have z : r 0 ^ (l - 1) / ρ < 1 := (div_lt_one hρ).2 (not_le.1 h)
    have := pow_lt_pow_right_of_lt_one₀ (by have := h0 0; positivity) z lN
    have := b N
    rw [hp] at this; rw [pow_one] at *; linarith

theorem periodic {k : Type} [Field k] {l : ℕ} [Fact l.Prime] [CharP k l]
    (hk : ∀ a : kˣ, ∃ n : ℕ, n.Coprime l ∧ a ^ n = 1) {I : Type} [Fintype I] (x : I → k) :
    (∃ N, 0 < N ∧ ∀ i j, x i ^ l ^ (N * j) = x i) ∧
      ∃ N : ℕ, N.Coprime l ∧ ∀ i, x i ≠ 0 → x i ^ N = 1 := by
  have : ∀ i, ∃ n : ℕ, n.Coprime l ∧ (x i ≠ 0 → x i ^ n = 1) := fun i => by
    by_cases h : x i = 0
    · exact ⟨1, by simp, fun e => absurd h e⟩
    · obtain ⟨n, a, b⟩ := hk (Units.mk0 _ h)
      exact ⟨n, a, fun _ => congrArg Units.val b⟩
  choose n h1 h2 using this
  have c : (∏ i, n i).Coprime l := Nat.Coprime.prod_left fun i _ => h1 i
  have d : ∀ i, x i ≠ 0 → x i ^ (∏ i, n i) = 1 := fun i hi => by
    obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    rw [hb, pow_mul, h2 i hi, one_pow]
  have p : 0 < ∏ i, n i := Nat.pos_of_ne_zero fun e => by
    rw [e] at c; exact (Fact.out : l.Prime).ne_one (by simpa using c)
  refine ⟨⟨(∏ i, n i).totient, Nat.totient_pos.2 p, fun i j => ?_⟩, _, c, d⟩
  by_cases h : x i = 0
  · rw [h, zero_pow (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)]
  · have := (Nat.ModEq.pow_totient c.symm).pow j
    rw [← pow_mul, one_pow] at this
    rw [pow_eq_pow_of_modEq this (d i h), pow_one]

variable {K E k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedField E] [NormedAlgebra K E] [IsUltrametricDist E] [FiniteDimensional K E] [IsGalois K E]
  [Field k] {c : k →+* K} {l : ℕ} [Fact l.Prime] [CharP k l] [CharP E l]

end LarsenPink.TameInertiaTriangularForm
end
section

open scoped MatrixGroups Matrix
open Matrix Polynomial

namespace LarsenPink.TameInertiaTriangularForm
variable {m l : ℕ} [Fact l.Prime] {k : Type} [Field k]

theorem const_mem [IsAlgClosed k] {Ω : Type} [Field Ω] (f : k →+* Ω) {N : ℕ} (hN : 0 < N) {x : Ω}
    (h : x ^ l ^ N = x) : x ∈ f.range := by
  let _ := f.toAlgebra
  have hi : IsIntegral k x := IsAlgebraic.isIntegral ⟨X ^ l ^ N - X, FiniteField.X_pow_card_pow_sub_X_ne_zero k
    hN.ne' (Fact.out : l.Prime).one_lt, by simp [h]⟩
  exact minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi))

theorem sol [IsAlgClosed k] {K E Ω : Type} [Field K] [Field E] [Field Ω] [Algebra K E] [Algebra K Ω]
    [CharP E l] [CharP Ω l] (c : k →+* K) (Y : ℕ → GL (Fin m) E) {N : ℕ} (hN : 0 < N)
    (per : ∀ i, Y (i + N) = Y i) (A : ℕ → Matrix (Fin m) (Fin m) K)
    (hφ : ∀ i, (Y i).val.map (frobenius E l) = (A i).map (algebraMap K E) * (Y (i + 1)).val)
    (ι σ : E →ₐ[K] Ω) (i : ℕ) : ∃ R : Matrix (Fin m) (Fin m) k,
      (Y i).val.map σ = (Y i).val.map ι * R.map ((algebraMap K Ω).comp c) := by
  let C : ℕ → Matrix (Fin m) (Fin m) Ω := fun i => (Y i)⁻¹.val.map ι * (Y i).val.map σ
  have a : ∀ i, (Y i).val.map σ = (Y i).val.map ι * C i := fun i => by
    simp only [C]; rw [← mul_assoc, ← Matrix.map_mul]; simp
  have b : ∀ (τ : E →ₐ[K] Ω) i, ((Y i).val.map τ).map (frobenius Ω l) =
      (A i).map (algebraMap K Ω) * (Y (i + 1)).val.map τ := fun τ i => by
    rw [show ((Y i).val.map τ).map (frobenius Ω l) = ((Y i).val.map (frobenius E l)).map τ by
      ext; simp [frobenius_def], hφ, Matrix.map_mul]
    congr 1; ext; simp
  have d : ∀ i, (C i).map (frobenius Ω l) = C (i + 1) := fun i => by
    have := congrArg (·.map (frobenius Ω l)) (a i)
    simp only [Matrix.map_mul] at this
    rw [b σ, a (i + 1), ← mul_assoc, ← b ι] at this
    exact ((GeneralLinearGroup.map ((frobenius Ω l).comp ι.toRingHom) (Y i)).isUnit.mul_left_cancel this).symm
  have e : ∀ n a b, C i a b ^ l ^ n = C (i + n) a b := fun n a b => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, ← add_assoc, ← d]; rfl
  have : ∀ a b, ∃ r, (algebraMap K Ω).comp c r = C i a b := fun a b =>
    const_mem _ hN ((e N a b).trans (by simp only [C, per]))
  choose R hR using this
  exact ⟨Matrix.of R, by rw [a]; congr 1; ext; simp [← hR]⟩

variable {K L : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedField L] [NormedAlgebra K L] [IsUltrametricDist L] [IsAlgClosed k] [CharP k l] [CharP L l]
  {c : k →+* K}

end LarsenPink.TameInertiaTriangularForm
end
section

open scoped MatrixGroups Matrix
open Matrix Polynomial UniformSpace

namespace LarsenPink.TameInertiaTriangularForm
section near
variable {F : Type} [NormedField F] [IsUltrametricDist F] {a b : F}
theorem norm_near (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this
theorem near_norm (h : ‖a - 1‖ < 1) : ‖a‖ = 1 := (norm_near (by rwa [norm_one])).trans norm_one
theorem near_mul (h : ‖a - 1‖ < 1) (h' : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, near_norm h, one_mul]) h)
theorem near_inv (h : ‖a - 1‖ < 1) : ‖a⁻¹ - 1‖ < 1 := by
  have : a ≠ 0 := norm_ne_zero_iff.1 (by rw [near_norm h]; exact one_ne_zero)
  rwa [show a⁻¹ - 1 = -(a⁻¹ * (a - 1)) by field_simp; ring, norm_neg, norm_mul, norm_inv, near_norm h,
    inv_one, one_mul]
theorem near_pow (h : ‖a - 1‖ < 1) (n : ℕ) : ‖a ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact near_mul ih h

theorem poly_norm {k : Type} [Field k] (c : k →+* F) (hc : ∀ a, a ≠ 0 → ‖c a‖ = 1) {u : F}
    (u1 : ‖u‖ < 1) (P : k[X]) : ‖P.eval₂ c u‖ ≤ 1 ∧ (P ≠ 0 → ∃ n : ℕ, ‖P.eval₂ c u‖ = ‖u‖ ^ n) := by
  have le : ∀ P : k[X], ‖P.eval₂ c u‖ ≤ 1 := fun P => by
    induction P using Polynomial.induction_on' with
    | add p q a b => rw [eval₂_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
    | monomial n a =>
      rw [eval₂_monomial, norm_mul, norm_pow]
      refine mul_le_one₀ ?_ (by positivity) (pow_le_one₀ (norm_nonneg _) u1.le)
      by_cases h : a = 0 <;> simp [h, hc]
  refine ⟨le P, fun h => ?_⟩
  obtain ⟨Q, e, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h 0
  refine ⟨P.rootMultiplicity 0, ?_⟩
  rw [map_zero, sub_zero, X_dvd_iff] at hQ
  conv_lhs => rw [e, ← Q.divX_mul_X_add]
  rw [eval₂_mul, norm_mul, norm_near (a := eval₂ c u (Q.divX * X + C (Q.coeff 0))) (b := c (Q.coeff 0)),
    hc _ hQ]
  · simp
  · rw [hc _ hQ, eval₂_add, eval₂_C, add_sub_cancel_right, eval₂_mul, eval₂_X, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (le _) (norm_nonneg _) u1
end near

variable {m l : ℕ} [Fact l.Prime] {k L : Type} [Field k] [NormedField L] [IsUltrametricDist L]
  [IsAlgClosed k] [CharP k l] [CharP L l]

end LarsenPink.TameInertiaTriangularForm
end
