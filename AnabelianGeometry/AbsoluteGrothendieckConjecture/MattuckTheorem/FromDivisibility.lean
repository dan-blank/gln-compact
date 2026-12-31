import AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Descent.FromCompleteField
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.ConstantFieldExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Divisors.ClassAsSumOfPoints
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Divisors.NonspecialDivisors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Divisors.PlaneModelSimplePoint
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.LocalRing.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.ChartsAtSimplePoint
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Reflection.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.LocalGroupLaw.StrictDerivative
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.SmallSubgroup.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.NumberFields.GaloisOrbits

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.CurvePicardCorrespondences

theorem coreStatement_of_complete_algClosed {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [CharZero C] (X : Cv C) : CoreStatement₂ X :=
  small_subgroup_of_charts_of_reflection X (placeIsSimplePointOfPlaneModel_holds X) (existsNonspecialDivisor_holds X) (placeChartsExist_holds X) (nonspecialDivisorReflection_holds X) groupProperty_holds₃

theorem descentTheorem_of_divisible_of_torsionCard (hV : JacobianDivisibleCharZero) (hD : TorsionCardCharZero) : DescentTheorem :=
  descentTheorem_of_complete_field hV hD (fun _ _ _ _ X => ⟨local_ring_at_simple_point X, placeIsSimplePointOfPlaneModel_holds X, classIsSumOfGenusPoints_holds X, constantFieldExtension_holds X⟩)
    fun _ _ _ _ _ _ X => coreStatement_of_complete_algClosed X

end AbsoluteGrothendieck.CurvePlaceCharts
