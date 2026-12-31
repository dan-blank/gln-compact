import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.PrimeToPHomForm.Main
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.FiniteFieldReduction
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.Hypotheses
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace PrimeToPHomForm

open B HR ConstantCurveSections RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap

variable {K : Type} [Field K] {p : ℕ}

def C0 (k0 : Subfield (HE.Cl K)) (y th : HE.Cl K) : IntermediateField (InverseFrobeniusLinearOrders.RationalBaseField₂ k0 y) (HE.Cl K) :=
  IntermediateField.adjoin (InverseFrobeniusLinearOrders.RationalBaseField₂ k0 y) {th}

end PrimeToPHomForm

open B HR ConstantCurveSections RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap

end G
end PadicSections
