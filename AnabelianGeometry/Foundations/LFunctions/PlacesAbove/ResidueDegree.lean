import Mathlib
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.FiniteResidueField
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.RootCongruence
import AnabelianGeometry.Foundations.LFunctions.ArtinInduction.Defs
import AnabelianGeometry.Foundations.LFunctions.HeckeRationality.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.ResidueMap
import AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter

noncomputable section

namespace PadicSections
namespace G
namespace ResidueCardinalityDegree

theorem card_res_congr {F : Type} [Field F] {s t : ValuationSubring F} (h : s = t) :
    Nat.card (IsLocalRing.ResidueField s) = Nat.card (IsLocalRing.ResidueField t) := by
  subst h; rfl

end ResidueCardinalityDegree
end G
end PadicSections
