import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPolynomialBound

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem tr_inj {f : K[X]} (C : KCurve K F f) {p : K[X]} (h : aeval C.x p = 0) : p = 0 :=
  (transcendental_iff.1 C.tr) p h

end HyperellipticPolynomialBound
end K
end PadicSections

end
