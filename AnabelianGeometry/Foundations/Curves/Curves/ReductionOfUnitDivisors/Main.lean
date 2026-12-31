import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfUnitDivisors.SinglePole
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfUnitDivisors.Splitting
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfUnitDivisors.PoleBound
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfUnitDivisors.ExactPoleOrder
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.Main

namespace PadicSections
namespace K

open B V

theorem RUnitTop_pole : RUnitS_Pole := RUnitSPole_main poleDegreeEqFieldDegree_holds

theorem RUnitTop_main (hR : RiemannRochAlgClosed.{0}) : Api_RedUnit5.{0} ∧ ReductionKeepsPrincipalRankOne.{0} :=
  RUnitCut_main (unit_divisor_reduction_single_pole hR RUnitTop_pole (RUnitSEx_main finrank_reductionSpan_eq hR RUnitTop_pole))
    RUnitSplit_main

end K
end PadicSections
