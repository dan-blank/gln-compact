import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section

namespace PadicSections.G.MatrixDensityViaProjection

open PadicSections.G.ThetaVarieties Matrix

section dens

variable {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n]

lemma mul_single_one_eq_sum_smul (a : Matrix n n F) (s j : n) :
    a * single s j (1 : F) = ∑ t, a t s • single t j (1 : F) := by
  ext r q
  rw [Matrix.sum_apply]
  by_cases hq : q = j
  · subst hq
    rw [mul_single_apply_same]
    simp [single_apply]
  · rw [mul_single_apply_of_ne (1 : F) s j r q hq a]
    simp [single_apply, Ne.symm hq]

lemma single_eq_smul_single_one (u v : n) (c : F) : single u v c = c • single u v (1 : F) := by
  rw [smul_single, smul_eq_mul, mul_one]

def projectionColumnMatrix (π : Matrix n n F →ₗ[F] Matrix n n F) (i j : n) : Matrix n n F :=
  Matrix.of fun r s => π (single s j 1) r i

lemma key_projection_apply_eq_sum (π : Matrix n n F →ₗ[F] Matrix n n F) (y : Matrix n n F) (r i : n) :
    π y r i = ∑ j, (projectionColumnMatrix π i j * y) r j := by
  conv_lhs => rw [matrix_eq_sum_single y]
  simp only [map_sum, Matrix.sum_apply, Matrix.mul_apply, projectionColumnMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
  rw [single_eq_smul_single_one, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

lemma projectionColumnMatrix_commute (E : Set (Matrix n n F))
    (π : Matrix n n F →ₗ[F] Matrix n n F) (hπ : ∀ a ∈ E, ∀ y, π (a * y) = a * π y)
    (i j : n) (a : Matrix n n F) (ha : a ∈ E) :
    projectionColumnMatrix π i j * a = a * projectionColumnMatrix π i j := by
  ext r s
  have h1 : (a * projectionColumnMatrix π i j) r s = π (a * single s j 1) r i := by
    rw [hπ a ha]
    simp [Matrix.mul_apply, projectionColumnMatrix]
  rw [h1, mul_single_one_eq_sum_smul, map_sum, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma projection_eq_self_of_mem_bicommutant (E : Set (Matrix n n F))
    (π : Matrix n n F →ₗ[F] Matrix n n F) (hπ : ∀ a ∈ E, ∀ y, π (a * y) = a * π y)
    (h1 : π 1 = 1) (x : Matrix n n F)
    (hx : ∀ c : Matrix n n F, (∀ a ∈ E, c * a = a * c) → c * x = x * c) : π x = x := by
  ext r i
  rw [key_projection_apply_eq_sum]
  have hc : ∀ j, projectionColumnMatrix π i j * x = x * projectionColumnMatrix π i j := fun j =>
    hx _ (fun a ha => projectionColumnMatrix_commute E π hπ i j a ha)
  simp_rw [hc]
  have h1' : ∀ t, (1 : Matrix n n F) t i = ∑ j, (projectionColumnMatrix π i j) t j := by
    intro t
    rw [← h1, key_projection_apply_eq_sum]
    simp
  calc ∑ j, (x * projectionColumnMatrix π i j) r j = ∑ t, x r t * ∑ j, projectionColumnMatrix π i j t j := by
        simp only [Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ∑ t, x r t * (1 : Matrix n n F) t i := by simp_rw [h1']
    _ = x r i := by rw [← Matrix.mul_apply, Matrix.mul_one]

end dens

end PadicSections.G.MatrixDensityViaProjection
