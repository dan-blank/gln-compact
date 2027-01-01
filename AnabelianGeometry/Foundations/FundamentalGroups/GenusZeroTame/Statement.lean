import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def closurePlacesOffSet {K : Type} [Field K] (S : Set (ValuationSubring K)) : Set (ValuationSubring (HE.Cl K)) :=
  {u | u ≠ ⊤ ∧ HE.below u ∉ S}

end GenusZeroPrimeToP
end G
end PadicSections
