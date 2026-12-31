import Mathlib
import AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Polynomial

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def BivariateEvalAtPoint {k : Type} [Field k] (a b : k) : k[X][X] →+* k :=
  (evalRingHom a).comp (evalRingHom (C b))

end G
end PadicSections
