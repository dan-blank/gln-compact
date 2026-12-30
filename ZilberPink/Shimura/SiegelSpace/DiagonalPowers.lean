import ZilberPink.Siegel.GaloisAction.TransformationLaw

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.PS
open Matrix Complex SiegelZilberPink SiegelZilberPink.ThetaGaloisAction
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  (e : μ ≃ ι × κ)
def dl (R : Type) [CommRing R] : Matrix ι ι R →ₐ[R] Matrix μ μ R :=
  AlgHom.ofLinearMap
    { toFun A := (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      map_add' A B := by rw [add_kronecker]; rfl
      map_smul' c A := by rw [smul_kronecker]; rfl }
    (by change ((1 : Matrix ι ι R) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e = 1
        rw [one_kronecker_one, submatrix_one_equiv])
    fun A B => by
      change ((A * B) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e =
        (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e * (B ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      rw [submatrix_mul_equiv, ← mul_kronecker_mul, mul_one]
variable {R R' : Type} [CommRing R] [CommRing R']
theorem diagonalPower_eq_kronecker (A : Matrix ι ι R) : dl e R A = (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e := rfl
theorem diagonalPower_apply (A : Matrix ι ι R) (i j : μ) : dl e R A i j = if (e i).2 = (e j).2 then A (e i).1 (e j).1 else 0 := by
  simp [diagonalPower_eq_kronecker, one_apply]
theorem diagonalPower_map (f : R → R') (h : f 0 = 0) (A : Matrix ι ι R) : (dl e R A).map f = dl e R' (A.map f) := by
  ext i j; simp only [map_apply, diagonalPower_apply]; split_ifs <;> simp [h]
theorem diagonalPower_transpose (A : Matrix ι ι R) : (dl e R A)ᵀ = dl e R Aᵀ := by
  ext i j; simp only [transpose_apply, diagonalPower_apply, eq_comm]
theorem diagonalPower_inv {A : Matrix ι ι R} (h : IsUnit A.det) : (dl e R A)⁻¹ = dl e R A⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, mul_nonsing_inv _ h, map_one])
def cl {X : Type} (y : μ → X) (k : κ) : ι → X := fun j => y (e.symm (j, k))
theorem cl_diagonalPower_mulVec (A : Matrix ι ι R) (y : μ → R) (k : κ) : cl e (dl e R A *ᵥ y) k = A *ᵥ cl e y k := by
  ext i
  simp only [cl, mulVec, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp [diagonalPower_apply]
omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
theorem dot_cl (x y : μ → R) : x ⬝ᵥ y = ∑ k, cl e x k ⬝ᵥ cl e y k := by
  simp only [cl, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
theorem diagonalPower_posDef {Y : Matrix ι ι ℝ} (h : Y.PosDef) : (dl e ℝ Y).PosDef := (h.kronecker PosDef.one).submatrix e.injective
theorem intCast_complex_diagonalPower (A : Matrix ι ι ℤ) : mc (dl e ℤ A) = dl e ℂ (mc A) := diagonalPower_map e _ (map_zero _) A
theorem ofReal_diagonalPower (A : Matrix ι ι ℝ) : rc (dl e ℝ A) = dl e ℂ (rc A) := diagonalPower_map e _ (map_zero _) A
theorem om_diagonalPower_eq_sum (Ω : Matrix ι ι ℤ) (x y : μ → ℂ) : om (dl e ℤ Ω) x y = ∑ k, om Ω (cl e x k) (cl e y k) := by
  simp only [om, intCast_complex_diagonalPower, dot_cl e, cl_diagonalPower_mulVec]
omit [DecidableEq κ] in
theorem ex_sum (f : κ → ℂ) : ex (∑ k, f k) = ∏ k, ex (f k) := by simp only [ex, Finset.mul_sum, exp_sum]
theorem matrixCongruentMod_diagonalPower {N : ℕ} {A B : Matrix ι ι ℤ} (h : MatrixCongruentMod N A B) : MatrixCongruentMod N (dl e ℤ A) (dl e ℤ B) := fun i j => by
  rw [← map_sub, diagonalPower_apply]; split_ifs
  exacts [h _ _, dvd_zero _]

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {χ' : (μ → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ Θ₂ : (ι → ℂ) → ℂ}
  {Θ' Θ₂' : (μ → ℂ) → ℂ}
theorem th_pow (D : Datum Ω χ J Θ) (D' : Datum (dl e ℤ Ω) χ' (dl e ℝ J) Θ') (h : ∀ m, χ' m = ∏ k, χ (cl e m k)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (cl e y k) = c * Θ' y := by
  suffices H : ∃ c : ℂ, (fun y => ∏ k, Θ (cl e y k)) = c • Θ' by
    obtain ⟨c, hc⟩ := H
    obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
    refine ⟨c, ?_, fun y => congrFun hc y⟩
    rintro rfl
    have := congrFun hc fun i => y₀ (e i).1
    rw [zero_smul] at this
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 this
    exact hy (Eq.trans (by congr 1; ext j; simp [cl]) hk)
  refine D'.uniq _ ⟨⟨?_, fun p q => ?_⟩, fun v hv y => ?_⟩ fun m => law_iff.2 fun y => ?_
  · exact continuous_finset_prod _ fun k _ => D.hol.1.1.comp (by unfold cl; fun_prop)
  · exact Differentiable.fun_finset_prod fun k _ => D.hol.1.2 (cl e p k) (cl e q k)
  · rw [om_diagonalPower_eq_sum, ← Finset.sum_neg_distrib, Finset.sum_div, ex_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => D.hol.2 (cl e v k) ?_ (cl e y k)
    rw [← cl_diagonalPower_mulVec, ← ofReal_diagonalPower, hv]; rfl
  · rw [om_diagonalPower_eq_sum, Finset.sum_div, ex_sum, h, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => D.theta_add_intVector (cl e m k) (cl e y k)
theorem marking_diagonalPower {σ : ℂ ≃+* ℂ} {u : ℕ → Matrix ι ι ℤ} (h : ThetaDataMarking Ω σ Θ Θ₂ u)
    (h1 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (cl e y k) = c * Θ' y) (h2 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ₂ (cl e y k) = c * Θ₂' y) :
    ThetaDataMarking (dl e ℤ Ω) σ Θ' Θ₂' fun N => dl e ℤ (u N) := by
  obtain ⟨c, c0, hc⟩ := h1
  obtain ⟨d, d0, hd⟩ := h2
  obtain ⟨a, a0, hv⟩ := h.val
  have s0 : σ c ≠ 0 := by simpa using c0
  refine ⟨fun N N' x y => matrixCongruentMod_diagonalPower e (h.coh N N' x y), fun N hN => (h.mul N hN).imp fun k hk => ⟨hk.1, ?_⟩,
    (σ c)⁻¹ * ((∏ _k : κ, a) * d), mul_ne_zero (inv_ne_zero s0) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => a0) d0),
    fun N N' x y z ⟨m, hm⟩ => ?_⟩
  · rw [diagonalPower_transpose, ← map_mul, ← map_mul, ← map_smul]; exact matrixCongruentMod_diagonalPower e hk.2
  · rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ s0, ← map_mul, ← hc, map_prod, mul_assoc, ← hd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [intCast_complex_diagonalPower, cl_diagonalPower_mulVec]
    exact hv N N' x y _ ⟨cl e m k, funext fun j => congrFun hm _⟩
end

variable {g G : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (ε : Fin G ≃ Fin g × κ)
def ee : SymplecticIndex G ≃ SymplecticIndex g × κ := (ε.sumCongr ε).trans (Equiv.sumProdDistrib _ _ _).symm
theorem diagonalPower_fromBlocks {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) :
    dl (ee ε) R (fromBlocks a b c d) = fromBlocks (dl ε R a) (dl ε R b) (dl ε R c) (dl ε R d) := by
  ext (i | i) (j | j) <;> rfl
theorem diagonalPower_symplecticJ (R : Type) [CommRing R] : dl (ee ε) R (J (Fin g) R) = J (Fin G) R := by
  rw [J, diagonalPower_fromBlocks, map_zero, map_neg, map_one, J]
theorem pow_pt {τ : Pt g} (h : τ ∈ siegel g) : dl ε ℂ τ ∈ siegel G ∧ cx (dl ε ℂ τ) = dl (ee ε) ℝ (cx τ) := by
  refine ⟨⟨by rw [Matrix.IsSymm, diagonalPower_transpose, h.1.eq], by rw [diagonalPower_map ε _ zero_im]; exact diagonalPower_posDef ε h.2⟩, ?_⟩
  rw [cx, cx, diagonalPower_fromBlocks, diagonalPower_map ε _ zero_im, diagonalPower_map ε _ zero_re, diagonalPower_inv ε h.2.det_pos.ne'.isUnit]
  simp only [map_mul, map_neg, map_add]
theorem exists_prod_theta_eq_mul_theta_diagonalPower (l1 : L1) {τ : Pt g} (h : τ ∈ siegel g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, thC τ (cl (ee ε) y k) = c * thC (dl ε ℂ τ) y := by
  refine th_pow (ee ε) (χ' := chi) (datum l1 h) ?_ fun m => ?_
  · rw [diagonalPower_symplecticJ, ← (pow_pt ε h).2]; exact datum l1 (pow_pt ε h).1
  · rw [chi, dot_cl ε, Finset.sum_div, ex_sum]; rfl
theorem mark_pow (l1 : L1) {σ : ℂ ≃+* ℂ} {τ τ' : Pt g} {u : ℕ → Mat g ℤ} (h : Mark σ τ τ' u) :
    Mark σ (dl ε ℂ τ) (dl ε ℂ τ') fun N => dl (ee ε) ℤ (u N) := by
  refine mark_iff.2 ⟨(pow_pt ε h.src).1, (pow_pt ε h.tgt).1, ?_⟩
  rw [← diagonalPower_symplecticJ ε]
  exact marking_diagonalPower (ee ε) (mark_iff.1 h).2.2 (exists_prod_theta_eq_mul_theta_diagonalPower ε l1 h.src) (exists_prod_theta_eq_mul_theta_diagonalPower ε l1 h.tgt)

end ShimuraZilberPink.PS
