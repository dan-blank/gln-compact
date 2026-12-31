import Functoriality.Statements.CentreFiniteness.Defs
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z
open AutomorphicRepresentation

namespace R
section z2
variable {T : Type} [Fintype T] {n : ℕ}

def K (τ : T) : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixTupleIndex T n) ℂ) := Matrix.of fun a b => X (τ, a, b)
def Y (y : MatrixTupleIndex T n → ℂ) (τ : T) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => y (τ, a, b)
variable {A : Type} [CommRing A] [Algebra ℝ A]

end z2
end R

end AutomorphicRepComparison.Z
