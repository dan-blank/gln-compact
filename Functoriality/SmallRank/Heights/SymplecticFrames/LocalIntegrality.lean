import Functoriality.SmallRank.Heights.SymplecticFrames.Defs
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

def IsIntegralMatrixAt {m k : Type} (v : Pl F) (A : Matrix m k F) : Prop := ∀ i j, CellEstimates.finitePlaceAbs₂ v (A i j) ≤ 1
section
variable {m k l : Type} {v : Pl F}
theorem IsIntegralMatrixAt.mul [Fintype k] {A : Matrix m k F} {B : Matrix k l F} (hA : IsIntegralMatrixAt v A) (hB : IsIntegralMatrixAt v B) :
    IsIntegralMatrixAt v (A * B) := fun i j => by
  rw [mul_apply]
  refine CellEstimates.finitePlaceAbs₂_sum_le v _ _ zero_le_one fun t _ => ?_
  rw [CellEstimates.finitePlaceAbs₂_mul]; exact mul_le_one₀ (hA _ _) (CellEstimates.finitePlaceAbs₂_nonneg _ _) (hB _ _)
theorem IsIntegralMatrixAt.transpose {A : Matrix m k F} (hA : IsIntegralMatrixAt v A) : IsIntegralMatrixAt v Aᵀ := fun i j => hA j i
theorem IsIntegralMatrixAt.add {A B : Matrix m k F} (hA : IsIntegralMatrixAt v A) (hB : IsIntegralMatrixAt v B) : IsIntegralMatrixAt v (A + B) :=
  fun i j => (CellEstimates.finitePlaceAbs₂_add_le v _ _).trans (max_le (hA i j) (hB i j))
theorem IsIntegralMatrixAt.one [DecidableEq m] : IsIntegralMatrixAt v (1 : Matrix m m F) := fun i j => by
  rw [one_apply]; split_ifs <;> simp [CellEstimates.finitePlaceAbs₂_one, CellEstimates.finitePlaceAbs₂_zero]
theorem IsInt.add {x y : m → F} (hx : IsInt x) (hy : IsInt y) : IsInt (x + y) := fun j => by
  obtain ⟨a, ha⟩ := hx j; obtain ⟨b, hb⟩ := hy j
  exact ⟨a + b, by simp [ha, hb]⟩
end

theorem exists_minor_ne {K κ : Type} [Field K] [Fintype κ] (R : Matrix (Fin n) κ K)
    (h : ∀ y, y ᵥ* R = 0 → y = 0) : ∃ σ : Fin n → κ, (R.submatrix id σ).det ≠ 0 := by
  classical
  have hli : LinearIndependent K R.row := by
    rw [← Matrix.vecMul_injective_iff]
    exact (injective_iff_map_eq_zero (R.vecMulLinear)).2 h
  have hr : Module.finrank K (Submodule.span K (Set.range R.col)) = n := by
    rw [← rank_eq_finrank_span_cols, hli.rank_matrix, Fintype.card_fin]
  obtain ⟨f, hf, -, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range R.col)
  choose σ hσ using hf
  refine ⟨fun i => σ (Fin.cast hr.symm i), ?_⟩
  have : LinearIndependent K (R.submatrix id fun i => σ (Fin.cast hr.symm i)).col := by
    have := hi.comp (Fin.cast hr.symm) (Fin.cast_injective _)
    have e : (R.submatrix id fun i => σ (Fin.cast hr.symm i)).col = f ∘ Fin.cast hr.symm := by
      ext i j; simp [← hσ]
    rw [e]; exact this
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 this)).ne_zero

theorem cramer_minor {K κ : Type} [Field K] (R : Matrix (Fin n) κ K) (σ : Fin n → κ)
    (h : (R.submatrix id σ).det ≠ 0) (i : Fin n) (j : κ) :
    (R.submatrix id σ).det * ((R.submatrix id σ)⁻¹ * R) i j =
      (R.submatrix id (Function.update σ i j)).det := by
  have := congrFun (det_smul_inv_mulVec_eq_cramer (R.submatrix id σ) (R.col j) (Ne.isUnit h)) i
  rw [cramer_apply] at this
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · congr 1; ext a b
    by_cases hb : b = i
    · subst hb; simp
    · simp [updateCol_ne hb, Function.update_of_ne hb]

theorem exists_max_minor (v : Pl F) (R : Rows F n) (h : ∀ y, y ᵥ* R = 0 → y = 0) :
    ∃ σ : Fin n → Fin n ⊕ Fin n, (R.submatrix id σ).det ≠ 0 ∧
      IsIntegralMatrixAt v ((R.submatrix id σ)⁻¹ * R) := by
  obtain ⟨σ0, h0⟩ := exists_minor_ne R h
  have : Nonempty (Fin n → Fin n ⊕ Fin n) := ⟨σ0⟩
  obtain ⟨σ, hσ⟩ := Finite.exists_max fun σ : Fin n → Fin n ⊕ Fin n =>
    CellEstimates.finitePlaceAbs₂ v (R.submatrix id σ).det
  have hp : 0 < CellEstimates.finitePlaceAbs₂ v (R.submatrix id σ).det := (CellEstimates.finitePlaceAbs₂_pos v h0).trans_le (hσ σ0)
  have hne : (R.submatrix id σ).det ≠ 0 := fun e => by rw [e, CellEstimates.finitePlaceAbs₂_zero] at hp; exact hp.false
  refine ⟨σ, hne, fun i j => ?_⟩
  have := hσ (Function.update σ i j)
  rw [← cramer_minor R σ hne, CellEstimates.finitePlaceAbs₂_mul] at this
  exact (mul_le_iff_le_one_right hp).1 this

theorem Prim.mInt {v : Pl F} {R : Rows F n} (h : Prim v R) : IsIntegralMatrixAt v R := fun i j => by
  have := (h (Pi.single i 1)).2 (fun t => by
    rw [Pi.single_apply]; split_ifs <;> simp [CellEstimates.finitePlaceAbs₂_one, CellEstimates.finitePlaceAbs₂_zero]) j
  rwa [single_one_vecMul] at this

theorem Prim.mul {v : Pl F} {R : Rows F n} (h : Prim v R) {a : Matrix (Fin n) (Fin n) F}
    (ha : ∀ y, LocInt v (y ᵥ* a) ↔ LocInt v y) : Prim v (a * R) := fun y => by
  rw [← vecMul_vecMul, h, ha]

end Fr
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

theorem HasBoundedIndex.inj {e : ℕ} (he : 1 ≤ e) {R : Rows F n} (h : HasBoundedIndex e R) (y : Fin n → F)
    (hy : y ᵥ* R = 0) : y = 0 := by
  ext j
  by_contra hj
  have he' : (e : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨a, ha⟩ := h.2 ((2 * e * y j)⁻¹ • y) (by
    rw [smul_vecMul, hy, smul_zero]; exact fun _ => ⟨0, by simp⟩) j
  have h2 : ((2 : ℕ) : 𝓞 F) * a = 1 := by
    apply RingOfIntegers.coe_injective
    simp only [map_mul, map_natCast, map_one]
    rw [← RingOfIntegers.coe_eq_algebraMap, ha]
    simp only [Pi.smul_apply, smul_eq_mul]
    have : y j ≠ 0 := hj
    field_simp
    norm_num
  have h3 := congrArg CellEstimates.nrm h2
  rw [CellEstimates.nrm_mul, CellEstimates.nrm_natCast, CellEstimates.nrm_one] at h3
  have h4 := CellEstimates.one_le_nrm (a := a) (by rintro rfl; simp at h2)
  have h5 : (1 : ℝ) < ((2 : ℕ) : ℝ) ^ Module.finrank ℚ F :=
    one_lt_pow₀ (by norm_num) (Nat.pos_iff_ne_zero.1 CellEstimates.finrank_pos')
  nlinarith

end Fr
end AdelicSymplecticBasics
end
end
