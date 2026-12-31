import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.ContinuousDeckTransformation
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TateModule
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements

open Matrix

namespace PadicSections
namespace B
namespace TranslateDifferenceClass

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem deg_single (V : HPlace K F) : degHom K F (Finsupp.single V 1) = (V.deg : ℤ) := by
  show HDiv.deg (Finsupp.single V 1) = _
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), one_mul]

end TranslateDifferenceClass
end B
end PadicSections
