import Mathlib.RingTheory.MvPolynomial.EulerIdentity

noncomputable section
namespace SteinbergRankThree.Casimir
open Finset MvPolynomial
set_option linter.unusedSectionVars false

variable {K σ ι : Type} [Field K] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

def op (p q : σ) : Module.End K (MvPolynomial σ K) := LinearMap.mulLeft K (X p) * (pderiv q).toLinearMap

def lie (a b : Fin 3) : Module.End K (MvPolynomial (ι × Fin 3) K) := ∑ j, op (j, a) (j, b)
def subst (g : Matrix (Fin 3) (Fin 3) K) : MvPolynomial (ι × Fin 3) K →ₐ[K] MvPolynomial (ι × Fin 3) K :=
  aeval fun p => ∑ b, g p.2 b • X (p.1, b)

end SteinbergRankThree.Casimir
