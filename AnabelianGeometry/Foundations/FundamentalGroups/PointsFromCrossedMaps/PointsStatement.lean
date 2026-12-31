import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.CrossedMaps
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace CrossedMapsToPoints

open GenusZeroPrimeToP Filter

variable {K : Type} [Field K]

def placeBelowCompositum₂ (ka' : Type) [Finite ka'] (u : ValuationSubring (HE.Cl K)) :
    ValuationSubring (ConstantFieldCompositum₃ ka' K) :=
  u.comap (algebraMap (ConstantFieldCompositum₃ ka' K) (HE.Cl K))

end CrossedMapsToPoints
end G
end PadicSections
