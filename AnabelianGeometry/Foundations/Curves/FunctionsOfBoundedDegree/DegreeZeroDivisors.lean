import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import AnabelianGeometry.Foundations.FundamentalGroups.Transport.ValuationSubrings
import AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlaceBelow
import AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterBound.DegreeOneResidues
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.Places

noncomputable section

namespace PadicSections
namespace G
namespace FixedPlaceDivisorDegree

open B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem deg_nonneg (hdeg1 : ∀ V : HPlace k L, V.deg = 1) (D : HDiv k L) (hD : ∀ V, 0 ≤ D V) :
    0 ≤ D.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_nonneg fun V _ => by rw [hdeg1]; simpa using hD V

end FixedPlaceDivisorDegree
end G
end PadicSections
