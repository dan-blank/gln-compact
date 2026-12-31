import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.SheafStatement
import AnabelianGeometry.Foundations.Statements.Sections.GenusZero
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.PermutationStatement
import AnabelianGeometry.Foundations.Curves.ReductionOfAction.FiniteOrbits
import AnabelianGeometry.Foundations.FieldTheory.FixedSeparatingElement.Main
import AnabelianGeometry.Foundations.Curves.GoodReduction.Lemmas
import AnabelianGeometry.Foundations.FundamentalGroups.Sections.FixedCuspReduction

noncomputable section

namespace PadicSections
namespace G
namespace PointFromGoodReduction

open B HR TowerReductionStatements

theorem ne_top_of {K : Type} [Field K] {u : ValuationSubring (HE.Cl K)}
    (h : HE.below u ≠ HE.below (⊤ : ValuationSubring (HE.Cl K))) : u ≠ ⊤ := by
  rintro rfl; exact h rfl

end PointFromGoodReduction
end G
end PadicSections
