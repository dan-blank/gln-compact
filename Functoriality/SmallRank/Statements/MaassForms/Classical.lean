import Mathlib
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ContDiff
noncomputable section
namespace MaassForm

def dd (u : ℂ) (f : ℍ → ℂ) (z : ℍ) : ℂ := deriv (fun t : ℝ => f (ofComplex (z + t * u))) 0

def hyperbolicLaplacian (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  -(z.im : ℂ) ^ 2 * (dd 1 (dd 1 f) z + dd Complex.I (dd Complex.I f) z)

end MaassForm
