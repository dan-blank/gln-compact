import Mathlib
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem ne_top_of_below_ne_top {K : Type} [Field K] (w : ValuationSubring (HE.Cl K))
    (h : HE.below w ≠ ⊤) : w ≠ ⊤ := by
  rintro rfl
  apply h
  ext a
  simp [HE.below]

end FunctionFieldLFunctionRoots
end G
end PadicSections
