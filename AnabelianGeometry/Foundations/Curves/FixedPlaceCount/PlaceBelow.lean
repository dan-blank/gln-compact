import Mathlib
import AnabelianGeometry.Foundations.Curves.FixedPlaceCount.FrobeniusOnPlaces
import AnabelianGeometry.Foundations.Curves.FixedPlaceCount.Restriction
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.TraceStatements
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.ResidueConstants
import AnabelianGeometry.Foundations.Curves.ReductionDescent.ContractionProper

noncomputable section

namespace PadicSections
namespace G
namespace PlaceBelowConstantExt

open B GeometricTowerFields GeometricPlaceAction PlaceRestrictionFrobenius

set_option linter.unusedSectionVars false

variable {p : ℕ} {K : Type} [Field K] (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L']
  (h1 : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)

theorem inclusion_algebraMap_constants_eq (c : kk p K) :
    IntermediateField.inclusion (GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1) (algebraMap (kk p K) (LL p K) c) =
      algebraMap (kk p K) L' c := by
  apply Subtype.ext; rw [h1]; rfl

def yP (x : HPlace (kk p K) L') : HPlace (kk p K) (LL p K) :=
  ⟨prj L' (GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1) x, fun c => by
    show IntermediateField.inclusion (GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1) (algebraMap (kk p K) (LL p K) c) ∈ x.1
    rw [inclusion_algebraMap_constants_eq L' h1]; exact x.2.1 c, (FunctionFieldLFunctionRoots.placeRestrictsToPlace_holds p K L' h1 x).1⟩

end PlaceBelowConstantExt
end G
end PadicSections
