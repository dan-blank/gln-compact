import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.RankOneFromRiemannRoch
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

namespace PadicSections
namespace K

open V

theorem rankOne_placeReduction : Api_RedPlace5.{0} := rankOne_placeReduction_of_riemannRoch riemannRoch_algClosed
theorem rankOne_unitReduction : Api_RedUnit5.{0} := rankOne_unitReduction_of_riemannRoch riemannRoch_algClosed
theorem rankOne_riemannRochSpaceLift : Api_LiftL5.{0} := rankOne_riemannRochSpaceLift_of_riemannRoch riemannRoch_algClosed
end K
end PadicSections
