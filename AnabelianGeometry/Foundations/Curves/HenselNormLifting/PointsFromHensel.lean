import Mathlib
import AnabelianGeometry.Foundations.Curves.HenselNormLifting.HenselEquations

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem map_mvPolynomial_eval_eq_eval_map {R k σ : Type} [CommRing R] [CommRing k] (φ : R →+* k)
    (x : σ → R) (p : MvPolynomial σ R) :
    φ (MvPolynomial.eval x p) = MvPolynomial.eval (φ ∘ x) (MvPolynomial.map φ p) := by
  rw [MvPolynomial.eval_map]
  change φ (MvPolynomial.eval₂ (RingHom.id R) x p) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

end G
end PadicSections
