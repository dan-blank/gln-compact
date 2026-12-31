import ForMathlib.Height.Roots
import ForMathlib.NumberField.House.Bounds
import ForMathlib.Polynomial.Divisibility.Resultant

open Module Function Real Matrix IsDedekindDomain

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem Place.abs_le_house_pow (w : Place K) {x : K} (hx : IsIntegral ℤ x) :
    w.abs x ≤ house x ^ w.arch := by
  cases w with
  | infinite v => simpa using v.le_house x
  | finite v => simpa using Place.abs_finite_le_one_of_isIntegral v hx

end NumberField
