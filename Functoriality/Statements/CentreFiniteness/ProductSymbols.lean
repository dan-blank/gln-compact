import Functoriality.Statements.CentreFiniteness.Defs
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z
namespace S
section gen
variable {A : Type} [Ring A] [Algebra ℂ A] {ι : Type}

def sym (e : ι → A) : MvPolynomial ι ℂ →ₗ[ℂ] A :=
  (MvPolynomial.basisMonomials ι ℂ).constr ℂ fun m => ((Finsupp.toMultiset m).toList.map e).prod

end gen

section der
variable {R : Type} [CommRing R] [Algebra ℂ R] {ι : Type} (e : ι → Module.End ℂ R)

def psi (ε : R →ₐ[ℂ] ℂ) (x : R) (c : ℂ) (ξ : ι → ℂ) :
    (Module.End ℂ R × MvPolynomial ι ℂ) →ₗ[ℂ] ℂ where
  toFun a := ε (a.1 x) - c * eval ξ a.2
  map_add' a b := by simp; ring
  map_smul' t a := by simp [MvPolynomial.smul_eval]; ring

end der
end S

end AutomorphicRepComparison.Z
end
