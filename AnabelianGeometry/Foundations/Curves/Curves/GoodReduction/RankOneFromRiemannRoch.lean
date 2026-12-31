import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.Main
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfUnitDivisors.Main
import AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.LiftingRiemannRochSpaces
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.ReductionIntoRiemannRochSpace
import AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.ValueAtPoint
import AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.UniformizerOrderOne
import AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.Main
import AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DegreeDrop

namespace PadicSections
namespace K

open V

theorem rankOne_placeReduction_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : Api_RedPlace5.{0} :=
  RPlace_main finrank_reductionSpan_eq RDegDrop_main hRR

theorem rankOne_unitReduction_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : Api_RedUnit5.{0} :=
  (RUnitTop_main hRR).1

theorem rankOne_riemannRochSpaceLift_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : Api_LiftL5.{0} :=
  RLiftL_main finrank_reductionSpan_eq (RPlaceInto_main (rankOne_unitReduction_of_riemannRoch hRR))

end K
end PadicSections
