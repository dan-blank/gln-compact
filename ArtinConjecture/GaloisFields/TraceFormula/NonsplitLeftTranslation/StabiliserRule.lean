import ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.BlockUnipotent
import ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.PointwiseReduction
import ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.ColumnCommutation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

def PartialRowMatrix (n j L : ℕ) (y : Fin L → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if h : i.val + 1 = j ∧ c.val < L then Q.e.f (y ⟨c.val, h.2⟩) else 0

section
variable {n r j L : ℕ}

theorem nRow_zc_eq_one_add_smul_partialRowMatrix (hLr : L < r) (hrj : r < j) (y : Fin L → Q.y.K) :
    Q.nRow n r j (-(Q.δv • Q.zc r L y)) = 1 + (-Q.δv) • PartialRowMatrix Q n j L y := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.nRow, QL.zc, PartialRowMatrix, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.neg_apply, Pi.smul_apply]
  by_cases h : i = c
  · subst h; split_ifs <;> first | (exfalso; omega) | simp
  · simp only [h, if_false, zero_add]
    split_ifs <;> first | (exfalso; omega) | ring | simp

theorem barM_partialRowMatrix (y : Fin L → Q.y.K) : Q.entrywiseConjugate (PartialRowMatrix Q n j L y) = PartialRowMatrix Q n j L y := by
  refine Matrix.ext fun a b => ?_
  simp only [QL.entrywiseConjugate, Matrix.map_apply, PartialRowMatrix, of_apply]
  split_ifs <;> simp [fixF]

theorem partialRowMatrix_mul_self (hLj : L + 1 < j) (y : Fin L → Q.y.K) : PartialRowMatrix Q n j L y * PartialRowMatrix Q n j L y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [PartialRowMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem partialRowMatrix_mul_lowerBlock (hLr : L < r) (y : Fin L → Q.y.K) (Y : Fin (n - r) → Fin r → Q.y.K) :
    PartialRowMatrix Q n j L y * LowerBlock Q n r Y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [PartialRowMatrix, LowerBlock, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem lowerBlock_mul_partialRowMatrix (hrj : r < j) (y : Fin L → Q.y.K) (Y : Fin (n - r) → Fin r → Q.y.K) :
    LowerBlock Q n r Y * PartialRowMatrix Q n j L y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [PartialRowMatrix, LowerBlock, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem Ty_eq_one_add_smul (hLr : L < r) (hrj : r < j) (y : Fin L → Q.y.K) :
    Q.LowerTranslatedPoint n r j L y = 1 + (2 * Q.δv) • (LowerBlock Q n r (Q.eJ n r j) + PartialRowMatrix Q n j L y) := by
  unfold QL.LowerTranslatedPoint
  have hLj : L + 1 < j := by omega
  rw [sX_eq_one_add_smul_lowerBlock, nRow_zc_eq_one_add_smul_partialRowMatrix Q hLr hrj]
  rw [act_lowshift Q _ _ ?_ ?_ ?_ ?_]
  · rw [barM_smul, barM_partialRowMatrix, map_neg, sig_delta, neg_neg]
    rw [smul_add, show (2 * Q.δv) • PartialRowMatrix Q n j L y = Q.δv • PartialRowMatrix Q n j L y + Q.δv • PartialRowMatrix Q n j L y by
      rw [two_mul, add_smul]]
    rw [neg_smul, sub_neg_eq_add, add_assoc]
  · rw [Matrix.smul_mul, Matrix.mul_smul, partialRowMatrix_mul_self Q hLj, smul_zero, smul_zero]
  · rw [Matrix.smul_mul, Matrix.mul_smul, partialRowMatrix_mul_lowerBlock Q hLr, smul_zero, smul_zero]
  · rw [barM_smul, barM_partialRowMatrix, Matrix.smul_mul, Matrix.mul_smul, lowerBlock_mul_partialRowMatrix Q hrj, smul_zero, smul_zero]
  · rw [barM_smul, barM_partialRowMatrix, Matrix.smul_mul, Matrix.mul_smul, partialRowMatrix_mul_self Q hLj, smul_zero, smul_zero]

end
end ArtinGaloisProofs.LeftColumnCoordinates
