import Functoriality.Statements.CentreFiniteness.Defs
import Functoriality.SmallRank.RealGroups.Capelli.Determinant
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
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
set_option linter.unusedVariables false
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
section act
variable {T : Type} {n : ℕ} {A : Type} [CommRing A] [Algebra ℝ A]
def psi (χ : T → A →ₐ[ℝ] ℂ) (h : GL (Fin n) A) : MvPolynomial (MatrixTupleIndex T n) ℂ →ₐ[ℂ] MvPolynomial (MatrixTupleIndex T n) ℂ :=
  aeval fun i => ∑ c, ∑ d, (χ i.1 (h.val c i.2.1) * χ i.1 (h⁻¹.val i.2.2 d)) • X (i.1, c, d)
end act
end AutomorphicRepComparison.Z.A
end
end
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z.A
open AutomorphicRepresentation AutomorphicRepComparison.Z
section sym
variable {B : Type} [Ring B] [Algebra ℂ B] {ι : Type}
def rc {G : Type} [Group G] (ρ : G →* B) (h : G) : B →ₐ[ℂ] B :=
  cj (ρ h) (ρ h⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]) (by rw [← map_mul, inv_mul_cancel, map_one])
end sym
end AutomorphicRepComparison.Z.A
end
end
