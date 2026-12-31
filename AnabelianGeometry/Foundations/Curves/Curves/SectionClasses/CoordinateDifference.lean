import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.PointOnCurve

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {O : ValuationSubring Om} {f : Om[X]}

theorem integral_const_eq_of_congr_at_place (V : B.HPlace Om F) (z : F) (a a' : O)
    (h : V.1.valuation (z - algebraMap Om F (a : Om)) < 1)
    (h' : V.1.valuation (z - algebraMap Om F (a' : Om)) < 1) : a = a' :=
  Subtype.ext (S4Nrm1_uniq V z _ _ h h')

end K
end PadicSections

end
