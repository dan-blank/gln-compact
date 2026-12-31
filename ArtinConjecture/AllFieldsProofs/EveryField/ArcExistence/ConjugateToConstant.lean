import ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF

theorem wt_mul_cst {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (i m k : Fin (n + 1)) :
    Gal.wt t i k * Gal.cst t i m k = Gal.wt t i m * Gal.wt t m k := by
  unfold Gal.wt Gal.cst
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> first | (exfalso; omega) | ring1

theorem wt_swap_mul_cst {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (i m k : Fin (n + 1)) :
    Gal.wt t k i * Gal.cst t i m k = Gal.wt t m i * Gal.wt t k m := by
  unfold Gal.wt Gal.cst
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> first | (exfalso; omega) | ring1

theorem toMat_dmul_zero_eq_mul {J : Type} [Fintype J] {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (l : J → R)
    (y z : Gal.Mat n R) : Gal.toMat t (LocalAtP.scaledMul 0 t l y z) = Gal.toMat t y * Gal.toMat t z := by
  ext i k
  simp only [Gal.toMat, LocalAtP.scaledMul, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := wt_mul_cst t i m k
  simp only [Pi.zero_apply, add_zero, Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one]
  linear_combination (y i m * z m k) * h

theorem weightedMatrix_dmul_zero_eq_mul {J : Type} [Fintype J] {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (l : J → R)
    (y z : Gal.Mat n R) :
    (Matrix.of fun i k => Gal.wt t k i * LocalAtP.scaledMul 0 t l y z i k : Gal.Mat n R) =
      (Matrix.of fun i k => Gal.wt t k i * y i k : Gal.Mat n R) * Matrix.of fun i k => Gal.wt t k i * z i k := by
  ext i k
  simp only [LocalAtP.scaledMul, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := wt_swap_mul_cst t i m k
  simp only [Pi.zero_apply, add_zero, Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one]
  linear_combination (y i m * z m k) * h

theorem toMat_transpose {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (y : Gal.Mat n R) :
    Gal.toMat t yᵀ = (Matrix.of fun i k => Gal.wt t k i * y i k : Gal.Mat n R)ᵀ := by
  ext i k; simp [Gal.toMat]

theorem wt_eq_one {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) {i k : Fin (n + 1)} (h : i ≤ k) :
    Gal.wt t i k = 1 := by
  unfold Gal.wt
  refine Finset.prod_eq_one fun j _ => ?_
  rw [if_neg]
  intro hj
  have : (i : ℕ) ≤ k := h
  omega

theorem toMat_of_upper {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (y : Gal.Mat n R)
    (hy : ∀ i k, k < i → y i k = 0) : Gal.toMat t y = y := by
  ext i k
  simp only [Gal.toMat, Matrix.of_apply]
  rcases le_or_gt i k with h | h
  · rw [wt_eq_one t h, one_mul]
  · rw [hy i k h, mul_zero]

theorem upMat_of_lower {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (y : Gal.Mat n R)
    (hy : ∀ i k, i < k → y i k = 0) : (Matrix.of fun i k => Gal.wt t k i * y i k : Gal.Mat n R) = y := by
  ext i k
  simp only [Matrix.of_apply]
  rcases le_or_gt k i with h | h
  · rw [wt_eq_one t h, one_mul]
  · rw [hy i k h, mul_zero]

end ArtinAllFieldsProofs.ArcExistence
