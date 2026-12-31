import Mathlib
import AnabelianGeometry.Foundations.LFunctions.PlacesAbove.FibreCriterion
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.ResidueMap
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation
import AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter

noncomputable section

namespace PadicSections
namespace G
namespace ResidueCardinalityDegree

open GaloisActionOnPlaces₄ PlaceFibreFixedField

theorem card_res_congr {F : Type} [Field F] {s t : ValuationSubring F} (h : s = t) :
    Nat.card (IsLocalRing.ResidueField s) = Nat.card (IsLocalRing.ResidueField t) := by
  subst h; rfl

end ResidueCardinalityDegree
end G
end PadicSections
