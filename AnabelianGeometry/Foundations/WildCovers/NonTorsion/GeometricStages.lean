import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs
import AnabelianGeometry.Foundations.WildCovers.BasePoints.Statement
import AnabelianGeometry.Foundations.WildCovers.NonTorsion.CurveAndCoverData

universe u

namespace PadicSections
namespace Y

open B

def PlaceExpansionExists : Prop :=
  ∀ (K' F : Type u) [Field K'] [Field F] [Algebra K' F], IsAlgClosed K' → IsFunField K' F →
    ∀ (Q : HPlace K' F) (t : F), IsUnif Q t → ∃ φ : F →ₐ[K'] LaurentSeries K', V.IsLaurentExpansionAt Q t φ

end Y
end PadicSections
