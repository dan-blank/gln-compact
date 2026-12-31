import Mathlib

namespace Science.SquareZeroUnits

def oneAdd {R : Type*} [Ring R] (n : R) (h : n * n = 0) : Rˣ where
  val := 1 + n
  inv := 1 - n
  val_inv := by simp [mul_sub, add_mul, h]
  inv_val := by simp [sub_mul, mul_add, h]

end Science.SquareZeroUnits
