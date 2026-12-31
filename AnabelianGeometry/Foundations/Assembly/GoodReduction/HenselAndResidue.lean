import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic
import AnabelianGeometry.Foundations.Curves.DivisorLifting.ReductionNotPower
import AnabelianGeometry.Foundations.Valuations.MultivariateHensel.Main
import AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement

namespace PadicSections
namespace G

theorem reductionOfNonPowerIsNonPower_holds : ReductionOfNonPowerIsNonPower :=
  reduction_not_pow_of_not_pow F0_holds.2.1 F0_holds.2.2.2.2.2.1

end G
end PadicSections
