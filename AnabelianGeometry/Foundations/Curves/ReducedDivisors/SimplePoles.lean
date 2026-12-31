import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PointInjectivity
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.ContinuousDeckTransformation
import AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import AnabelianGeometry.Foundations.WildCovers.NonTorsion.LocalData
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

open Classical

theorem deg_single_of_isFunField (hF : IsFunField k F) (P : HPlace k F) (n : ℤ) :
    HDiv.deg (Finsupp.single P n) = n := by
  obtain ⟨-, -, -, -, -, h1, -⟩ := V.CBaseT_base k F hF
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), h1 P]; simp

end G
end PadicSections
