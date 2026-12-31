import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.PrimeToPHomForm.OrdinaryWords
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.SUnits
import AnabelianGeometry.Foundations.Curves.WeilBound.Defs

noncomputable section

namespace PadicSections
namespace G

open B HR ConstantCurveSections RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap

variable {K : Type} [Field K]

abbrev ModelFunctionField (k0 : Subfield (HE.Cl K)) (y th : HE.Cl K) :
    IntermediateField (InverseFrobeniusLinearOrders.RationalBaseField₂ k0 y) (HE.Cl K) := PrimeToPHomForm.C0 (K := K) k0 y th

end G
end PadicSections
