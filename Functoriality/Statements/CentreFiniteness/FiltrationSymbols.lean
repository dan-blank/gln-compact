import Functoriality.Statements.CentreFiniteness.Defs
import Functoriality.SmallRank.RealGroups.Capelli.Determinant
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
noncomputable section
namespace AutomorphicRepComparison.Z.A
open AutomorphicRepresentation AutomorphicRepComparison.Z
section alg
variable {B : Type} [Ring B] [Algebra ℂ B] {ι : Type} (e : ι → B)
abbrev Sp : Submodule ℂ B := Submodule.span ℂ (Set.range e)
end alg
end AutomorphicRepComparison.Z.A
end
end
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
noncomputable section
namespace AutomorphicRepComparison.Z.A
open AutomorphicRepresentation AutomorphicRepComparison.Z
section cd
variable {B : Type} [Ring B] [Algebra ℂ B] {n : ℕ}
def cj (r s : B) (h1 : r * s = 1) (h2 : s * r = 1) : B →ₐ[ℂ] B where
  toFun x := r * x * s
  map_one' := by simpa using h1
  map_mul' x y := by
    calc r * (x * y) * s = r * x * 1 * y * s := by simp only [mul_one, mul_assoc]
      _ = r * x * s * (r * y * s) := by rw [← h2]; simp only [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]
  commutes' c := by
    rw [← Algebra.commutes, mul_assoc, h1, mul_one]
end cd
end AutomorphicRepComparison.Z.A
end
end
