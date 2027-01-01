import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import AnabelianGeometry.Foundations.Curves.FunctionDegree.DivisorDegree
import AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem place_deg_eq_one_of_isAlgClosed₂ [IsAlgClosed k] (hF : IsFunField k F) (W : HPlace k F) : W.deg = 1 :=
  (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1 W

end G
end PadicSections
