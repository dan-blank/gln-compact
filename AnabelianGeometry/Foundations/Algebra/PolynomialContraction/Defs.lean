import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

variable {R : Type} [CommRing R]

def SpanXXSq (R : Type) [CommRing R] : Submodule R R[X] := Submodule.span R {X, X ^ 2}

end Hzk
end G
end PadicSections
