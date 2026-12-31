import ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinAllFieldsProofs.SelmerBlockMultiplicativity
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Polynomial
variable {n : ℕ} {k : Type} [Field k]

theorem charpoly_prod (y : Mat n k) : (toMat 0 y).charpoly = ∏ i, (X - Polynomial.C (y i i)) := by
  rw [Matrix.charpoly_of_upperTriangular]
  · simp only [toMat_apply, wt_self, one_mul]
  · intro i l (x : l < i)
    rw [toMat_apply, show wt (0 : Fin n → k) i l = 0 from Finset.prod_eq_zero (Finset.mem_univ ⟨l, by omega⟩) (if_pos ⟨le_rfl, x⟩), zero_mul]

theorem isUnit_of_diag {a : MatrixVectorAlgebra n k} (h : ∀ i, a.y i i ≠ 0) : IsUnit a := by
  let P := (toMat 0 a.y).charpoly
  obtain ⟨c, hc⟩ : X ∣ P - Polynomial.C (P.coeff 0) := X_dvd_iff.2 (by simp)
  have hne : P.coeff 0 ≠ 0 := by
    simp only [P, charpoly_prod, coeff_zero_prod, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
    exact Finset.prod_ne_zero_iff.2 fun i _ => neg_ne_zero.2 (h i)
  let b : MatrixVectorAlgebra n k := -(P.coeff 0)⁻¹ • aeval a c
  have key : a * aeval a c = aeval a P - algebraMap k _ (P.coeff 0) := by
    rw [← aeval_C, ← map_sub, hc, map_mul, aeval_X]
  have hy : (a * b - 1).y = 0 := by
    apply (Ot.of (0 : Fin n → k)).injective
    rw [← MatrixVectorAlgebra.toOt_eq_of, map_zero]
    simp only [b, mul_smul_comm, key, map_sub, map_one, map_smul, ← aeval_algHom_apply, AlgHom.commutes]
    rw [show aeval (MatrixVectorAlgebra.toTriangularAlgebra a) P = 0 from Ot.aeval_charpoly 0 a.y, zero_sub, smul_neg, neg_smul, neg_neg,
      Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hne, one_smul, sub_self]
  have hz : (a * b - 1) * (a * b - 1) = 0 := by ext <;> simp [hy]
  have hab : IsUnit (a * b) := by
    have : IsNilpotent (a * b - 1) := ⟨2, by rw [pow_two, hz]⟩
    simpa using this.isUnit_one_add
  have hcomm : Commute a b := (show Commute a (aeval a c) from by simpa only [aeval_X] using (Commute.all X c).map (aeval a)).smul_right _
  exact (hcomm.isUnit_mul_iff.1 hab).1

end ArtinAllFieldsProofs.SelmerBlockMultiplicativity
