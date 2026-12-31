import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.DirichletApproximation
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Telescoping
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Defs
section
open Matrix
noncomputable section
namespace AdelicSymplecticBasics
variable {n : ℕ}

theorem exists_upperTriangular_cholesky_of_posDef {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, j < i → A i j = 0) ∧ Aᵀ * G * A = 1 := by
  have h1 := LDL.diag_eq_lowerInv_conj hG
  have hp : (LDL.diag hG).PosDef := by
    rw [h1]
    exact hG.mul_mul_conjTranspose_same (vecMul_injective_of_invertible _)
  have hd : ∀ i, 0 < LDL.diagEntries hG i := fun i => by
    simpa [LDL.diag] using hp.diag_pos (i := i)
  refine ⟨(LDL.lowerInv hG)ᵀ * diagonal fun i => (√(LDL.diagEntries hG i))⁻¹, fun i j h => ?_, ?_⟩
  · rw [mul_diagonal, transpose_apply, LDL.isLowerTriangular_lowerInv hG (OrderDual.toDual_lt_toDual.2 h), zero_mul]
  · rw [conjTranspose_eq_transpose_of_trivial] at h1
    rw [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc G, ← Matrix.mul_assoc (LDL.lowerInv hG),
      ← Matrix.mul_assoc (LDL.lowerInv hG), ← h1, LDL.diag, diagonal_mul_diagonal,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    have := hd i
    have h2 := Real.mul_self_sqrt this.le
    have h3 := Real.sqrt_pos.2 this
    field_simp; linarith

theorem r_split {R : Type} [Field R] {A : Matrix (Fin n) (Fin n) R} (h : ∀ i j, j < i → A i j = 0)
    (hd : A.det ≠ 0) : ∃ ν t : GL (Fin n) R, UpperUni ν.val ∧ IsDiag' t ∧ (ν * t).val = A := by
  have h0 : ∀ i, A i i ≠ 0 := fun i hi => hd (by
    rw [det_of_isUpperTriangular fun i j hij => h i j hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have ht : (diagonal fun i => A i i).det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => h0 i
  have hi : (diagonal fun i => A i i)⁻¹ = diagonal fun i => (A i i)⁻¹ :=
    inv_eq_right_inv (by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; simp [h0 i])
  refine ⟨GeneralLinearGroup.mkOfDetNeZero A hd * (GeneralLinearGroup.mkOfDetNeZero _ ht)⁻¹,
    GeneralLinearGroup.mkOfDetNeZero _ ht, ?_, fun i j hij => diagonal_apply_ne _ hij, ?_⟩
  · have : (GeneralLinearGroup.mkOfDetNeZero A hd *
        (GeneralLinearGroup.mkOfDetNeZero _ ht)⁻¹).val = A * diagonal fun i => (A i i)⁻¹ := by
      rw [← hi]; simp
    rw [this]
    exact ⟨fun i => by simp [h0 i], fun i j hij => by simp [h i j hij]⟩
  · rw [inv_mul_cancel_right]; rfl

theorem r_complete {Q : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ} (h1 : Q * Qᵀ = 1)
    (h2 : Q * J (Fin n) ℝ * Qᵀ = 0) : ∃ k : Mat n ℝ, InRealMaxCompactSp k ∧ k.toRows₂ = Q := by
  have hJ : ∀ X : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ, J (Fin n) ℝ * (J (Fin n) ℝ * X) = -X :=
    fun X => by rw [← Matrix.mul_assoc, J_squared]; simp
  rw [Matrix.mul_assoc] at h2
  refine ⟨fromRows (Q * J (Fin n) ℝ) Q, ⟨?_, ?_⟩, toRows₂_fromRows _ _⟩
  · rw [SymplecticGroup.mem_iff, fromRows_mul, transpose_fromRows, fromRows_mul_fromCols]
    simp only [transpose_mul, J_transpose, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, hJ,
      h1, h2, neg_neg]
    simp [J]
  · rw [transpose_fromRows, fromRows_mul_fromCols]
    simp only [transpose_mul, J_transpose, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, hJ,
      h1, h2, neg_neg]
    simp

theorem r_rows_iso {R : Type} [Field R] {h : Mat n R} (hh : h ∈ Sp n R) :
    h.toRows₂ * J (Fin n) R * h.toRows₂ᵀ = 0 ∧
      h.toRows₂ * (J (Fin n) R * h.toRows₁ᵀ) = 1 := by
  rw [SymplecticGroup.mem_iff, ← fromRows_toRows h, fromRows_mul, transpose_fromRows,
    fromRows_mul_fromCols] at hh
  conv_rhs at hh => rw [J]
  rw [fromBlocks_inj] at hh
  exact ⟨hh.2.2.2, by rw [← Matrix.mul_assoc]; exact hh.2.2.1⟩

theorem iwasawa_real {h : Mat n ℝ} (hh : h ∈ Sp n ℝ) : ∃ (ν t : GL (Fin n) ℝ) (k : Mat n ℝ),
    UpperUni ν.val ∧ IsDiag' t ∧ InRealMaxCompactSp k ∧ h.toRows₂ = ((ν * t)⁻¹).valᵀ * k.toRows₂ := by
  obtain ⟨h0, h1⟩ := r_rows_iso hh
  have hG : (h.toRows₂ * h.toRows₂ᵀ).PosDef := CellEstimates.posDef_of_minor (by rw [h1]; simp)
  obtain ⟨A, hA, e⟩ := exists_upperTriangular_cholesky_of_posDef hG
  have hd : A.det ≠ 0 := fun h0 => by
    have := congrArg det e
    rw [det_mul, h0] at this; simp at this
  obtain ⟨ν, t, hν, ht, e2⟩ := r_split hA hd
  obtain ⟨k, hk, e3⟩ := r_complete (Q := Aᵀ * h.toRows₂)
    (by rw [← e]; simp [transpose_mul, Matrix.mul_assoc])
    (by
      rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (J _ _),
        ← Matrix.mul_assoc h.toRows₂, ← Matrix.mul_assoc h.toRows₂, h0]
      simp)
  refine ⟨ν, t, k, hν, ht, hk, ?_⟩
  rw [e3, ← e2, ← Matrix.mul_assoc, ← transpose_mul, Units.mul_inv, transpose_one, Matrix.one_mul]

theorem InRealMaxCompactSp.rows {k : Mat n ℝ} (hk : InRealMaxCompactSp k) : k.toRows₂ * k.toRows₂ᵀ = 1 := by
  have := hk.2
  rw [← fromRows_toRows k, transpose_fromRows, fromRows_mul_fromCols, ← fromBlocks_one,
    fromBlocks_inj] at this
  exact this.2.2.2

end AdelicSymplecticBasics
end
end
