import Mathlib

noncomputable section
namespace AutomorphicGLn.Family.Ground
open Matrix

variable {n : ℕ} {R R' ι : Type*} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]

def rows (i : Fin n) (g : Matrix (Fin n) (Fin n) R) : Matrix {j // i ≤ j} (Fin n) R := g.submatrix Subtype.val id

def top (g : Matrix (Fin n) (Fin n) R) : R := ∏ i, (rows i g * (rows i g)ᵀ).det

theorem map_top (f : R →+* R') (g : Matrix (Fin n) (Fin n) R) : f (top g) = top (g.map f) := by
  simp only [top, map_prod, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]; rfl

@[simp] theorem top_one : top (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  change (((1 : Matrix (Fin n) (Fin n) R) * 1ᵀ).submatrix (Subtype.val (p := (i ≤ ·))) Subtype.val).det = 1
  rw [transpose_one, mul_one, submatrix_one _ Subtype.val_injective, det_one]

end AutomorphicGLn.Family.Ground
