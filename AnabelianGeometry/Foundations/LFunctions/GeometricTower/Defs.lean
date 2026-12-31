import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueRatio.LFunctionRationality
import AnabelianGeometry.Foundations.LFunctions.EulerProducts.Defs

noncomputable section

namespace PadicSections
namespace G
namespace GeometricTowerFields

open B CurveTraceFormula EigenvalueRatioUnit

variable (p : ℕ) (K : Type) [Field K]

abbrev kk : Subfield (HE.Cl K) := Subfield.closure (HE.kSet (K := K) p)

abbrev LL : IntermediateField K (HE.Cl K) :=
  IntermediateField.adjoin K ((kk p K : Subfield (HE.Cl K)) : Set (HE.Cl K))

instance algebra_constants_constantExtension : Algebra (kk p K) (LL p K) :=
  (RingHom.codRestrict (kk p K).subtype (LL p K)
    (fun x => IntermediateField.subset_adjoin K _ x.2)).toAlgebra

variable {p K}

end GeometricTowerFields
end G
end PadicSections
