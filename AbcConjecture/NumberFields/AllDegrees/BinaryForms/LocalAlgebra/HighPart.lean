import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.TaylorStatement
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorHighPart

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm.AlgebraAtPrime (lowSum)
open AbcNumberFields.BinaryForm.AlgebraAtPrime.HighPart (UnivIncrementVar relWeight cofWeight univRel univCof univInc relMon univInc_isobaric
  weight_eq_deg deg_relMon dLe_mono dLe_prod ev_dLe)

namespace HighPart

section special
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)}
  {w : WittVector p (O K (depOne r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def special (r : ℕ) (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)) (w : WittVector p (O K (depOne r m))) :
    MvPolynomial (UnivIncrementVar m) K →ₐ[K] O K (depOne r m) :=
  aeval (Sum.elim (fun v => (relPointOne p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

end special

end HighPart

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
