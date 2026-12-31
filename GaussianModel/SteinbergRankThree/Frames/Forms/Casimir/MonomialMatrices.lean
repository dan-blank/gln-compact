import GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.Defs
import GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.Eigenvalues
import GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.Polarisation

noncomputable section
namespace SteinbergRankThree.Casimir
open Finset MvPolynomial
set_option linter.unusedSectionVars false

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

def expo (e : Mono d) : ι × Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun p => (e p.1).1 p.2

@[simp] theorem monomialExponent_apply (e : Mono d) (p) : expo e p = (e p.1).1 p.2 := rfl
@[simp] theorem monomialExponent_inj {e f : Mono d} : expo e = expo f ↔ e = f := ⟨fun h => by ext j a; exact DFunLike.congr_fun h (j, a), congrArg _⟩

def total (e : Mono d) (a : Fin 3) : ℕ := ∑ j, (e j).1 a

def term (e : Mono d) : MvPolynomial (ι × Fin 3) K := monomial (expo e) 1

variable (d) in
def mat : Module.End K (MvPolynomial (ι × Fin 3) K) →+ Matrix (Mono d) (Mono d) K :=
  .mk' (fun T => .of fun e f => (T (term f)).coeff (expo e)) fun _ _ => by ext; simp

theorem mat_apply (T) (e f : Mono d) : mat (K := K) d T e f = (T (term f)).coeff (expo e) := rfl

variable (d) in
def rep (g : Matrix (Fin 3) (Fin 3) K) := mat d (subst g).toLinearMap

end SteinbergRankThree.Casimir
