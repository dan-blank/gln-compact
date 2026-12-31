import ForMathlib.Compatibility02.Lemmas
import ForMathlib.Compatibility.ShortNames
later_mathlib

namespace MvPowerSeries

variable {σ τ A B k : Type*} [CommRing A] [CommRing B] [Field k]

instance isDomain [IsDomain A] : IsDomain (MvPowerSeries σ A) := NoZeroDivisors.to_isDomain _

instance charZero [CharZero A] : CharZero (MvPowerSeries σ A) :=
  (constantCoeff (σ := σ) (R := A)).charZero

end MvPowerSeries
