import Mathlib

noncomputable section
namespace GaussianFoundations.Motives.Induction
open InnerProductSpace
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (M N : V →L[ℝ] V)

local notation "𝐞" => stdOrthonormalBasis ℝ V

def mat : (V →L[ℝ] V) ≃ₐ[ℝ] Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
  (Module.End.toContinuousLinearMap V).symm.trans (LinearMap.toMatrixAlgEquiv (𝐞).toBasis)

theorem mat_apply (i j) : mat M i j = ⟪𝐞 i, M (𝐞 j)⟫ :=
  (LinearMap.toMatrix_apply (𝐞).toBasis (𝐞).toBasis M.toLinearMap i j).trans ((𝐞).repr_apply_apply _ i)

theorem det_mat : M.det = (mat M).det := (LinearMap.det_toMatrix (𝐞).toBasis M.toLinearMap).symm

theorem contDiff_det : ContDiff ℝ 1 fun M : V →L[ℝ] V => M.det := by
  simp only [det_mat, Matrix.det_apply', mat_apply]
  exact .sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => contDiff_const.inner ℝ (by fun_prop))

def detFDeriv : (V →L[ℝ] V) →L[ℝ] ℝ := fderiv ℝ ContinuousLinearMap.det M

@[fun_prop] theorem continuous_detDeriv : Continuous (detFDeriv (V := V)) := contDiff_det.continuous_fderiv one_ne_zero

end GaussianFoundations.Motives.Induction
