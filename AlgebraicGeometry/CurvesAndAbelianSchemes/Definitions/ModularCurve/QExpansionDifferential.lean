import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Kaehler.Basic

set_option autoImplicit false

noncomputable section

open HahnSeries

namespace ModularCurve

section Theta

variable (L : Type*) [Field L]

def thetaL : LaurentSeries L →ₗ[L] LaurentSeries L where
  toFun f := single (1 : ℤ) (1 : L) * LaurentSeries.derivative L f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by
    rw [map_smul, RingHom.id_apply, ← single_zero_mul_eq_smul, ← single_zero_mul_eq_smul,
      mul_left_comm]

variable {L} in

theorem thetaL_apply (f : LaurentSeries L) :
    thetaL L f = single (1 : ℤ) (1 : L) * LaurentSeries.derivative L f :=
  rfl

end Theta

end ModularCurve

namespace AlgebraicCurve

end AlgebraicCurve

end
