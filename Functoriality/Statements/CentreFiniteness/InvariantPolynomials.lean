import Functoriality.Statements.CentreFiniteness.Defs
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z
namespace I
open AutomorphicRepresentation
variable {T : Type} {n : ℕ}
def res : MvPolynomial (MatrixTupleIndex T n) ℂ →ₐ[ℂ] MvPolynomial (T × Fin n) ℂ :=
  aeval fun i => if i.2.1 = i.2.2 then X (i.1, i.2.1) else 0
theorem mp (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ) :
    M * (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ.symm id = M.submatrix id σ := by
  ext a b
  simp [Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]
end I
end AutomorphicRepComparison.Z
