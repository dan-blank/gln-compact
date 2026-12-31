import Mathlib

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.Count
open Filter Topology

def Rel {K : ℕ} {ι L : Type} (R : L → MvPolynomial (ι ⊕ Fin K) ℂ) (d : ι → ℂ) (ζ : Fin K → ℂ) :
    Prop := ∀ l, MvPolynomial.eval (Sum.elim d ζ) (R l) = 0

end SiegelZilberPink.Count
