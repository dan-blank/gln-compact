import Mathlib
import AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords
import AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.UnimodularPairs

noncomputable section

namespace PadicSections
namespace G
namespace PsiRankOne

open TruncatedWittModel WordOperatorAppend UnimodularBezout

def psi {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (e : M →ₗ[R] M)
    (b : Module.Basis (Fin 1) R (LinearMap.range e)) : M →ₗ[R] R :=
  (b.coord 0).comp e.rangeRestrict

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

end PsiRankOne
end G
end PadicSections
