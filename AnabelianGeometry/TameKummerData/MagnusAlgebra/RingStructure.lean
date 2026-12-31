import AnabelianGeometry.TameKummerData.MagnusAlgebra.Basic

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def trShift (a : ι) (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := fun w => f (a :: w)

theorem ncSeries_mul_apply_nil (f g : NoncommPadicPowerSeries p ι) : mul f g [] = f [] * g [] := by
  simp [mul]

theorem ncSeries_mul_apply_cons (f g : NoncommPadicPowerSeries p ι) (a : ι) (w : List ι) :
    mul f g (a :: w) = f [] * g (a :: w) + mul (trShift a f) g w := by
  simp only [mul, List.length_cons]
  rw [Finset.sum_range_succ']
  simp [trShift, add_comm]

theorem ncSeries_add_mul_apply (f g h : NoncommPadicPowerSeries p ι) (w : List ι) :
    mul (add f g) h w = mul f h w + mul g h w := by
  simp [mul, add, add_mul, Finset.sum_add_distrib]

theorem ncSeries_mul_add_apply (f g h : NoncommPadicPowerSeries p ι) (w : List ι) :
    mul f (add g h) w = mul f g w + mul f h w := by
  simp [mul, add, mul_add, Finset.sum_add_distrib]

theorem ncSeries_smul_mul_apply (c : ℤ_[p]) (f g : NoncommPadicPowerSeries p ι) (w : List ι) :
    mul (smul c f) g w = c * mul f g w := by
  simp [mul, smul, Finset.mul_sum, mul_assoc]

theorem ncSeries_zero_mul_apply (f : NoncommPadicPowerSeries p ι) (w : List ι) : mul tZero f w = 0 := by
  simp [mul, tZero]

theorem ncSeries_mul_zero_apply (f : NoncommPadicPowerSeries p ι) (w : List ι) : mul f tZero w = 0 := by
  simp [mul, tZero]

theorem ncSeries_shift_mul (a : ι) (f g : NoncommPadicPowerSeries p ι) :
    trShift a (mul f g) = add (smul (f []) (trShift a g)) (mul (trShift a f) g) := by
  funext v
  simp [trShift, add, smul, ncSeries_mul_apply_cons]

theorem ncSeries_mul_assoc (f g h : NoncommPadicPowerSeries p ι) : mul (mul f g) h = mul f (mul g h) := by
  funext w
  induction w generalizing f with
  | nil => simp [ncSeries_mul_apply_nil, mul_assoc]
  | cons a w ih =>
    simp only [ncSeries_mul_apply_cons, ncSeries_mul_apply_nil, ncSeries_shift_mul, ncSeries_add_mul_apply, ncSeries_smul_mul_apply]
    rw [ih]
    ring

theorem ncSeries_shift_one (a : ι) : trShift a (one : NoncommPadicPowerSeries p ι) = tZero := by
  funext v
  simp [trShift, one, tZero]

theorem ncSeries_one_mul (f : NoncommPadicPowerSeries p ι) : mul one f = f := by
  funext w
  cases w with
  | nil => simp [ncSeries_mul_apply_nil, one]
  | cons a w => simp [ncSeries_mul_apply_cons, ncSeries_shift_one, ncSeries_zero_mul_apply, one]

theorem ncSeries_mul_one (f : NoncommPadicPowerSeries p ι) : mul f one = f := by
  funext w
  induction w generalizing f with
  | nil => simp [ncSeries_mul_apply_nil, one]
  | cons a w ih =>
    rw [ncSeries_mul_apply_cons, ih]
    simp [one, trShift]

theorem ncSeries_mul_add (f g h : NoncommPadicPowerSeries p ι) : mul f (add g h) = add (mul f g) (mul f h) := by
  funext w; rw [ncSeries_mul_add_apply]; rfl

theorem ncSeries_add_mul (f g h : NoncommPadicPowerSeries p ι) : mul (add f g) h = add (mul f h) (mul g h) := by
  funext w; rw [ncSeries_add_mul_apply]; rfl

@[instance_reducible]
def trRingInst : Ring (NoncommPadicPowerSeries p ι) where
  add := add
  add_assoc f g h := funext fun w => add_assoc (f w) (g w) (h w)
  zero := tZero
  zero_add f := funext fun w => zero_add (f w)
  add_zero f := funext fun w => add_zero (f w)
  nsmul n f := smul (n : ℤ_[p]) f
  nsmul_zero f := funext fun w => by
    show ((0 : ℕ) : ℤ_[p]) * f w = tZero w
    simp [tZero]
  nsmul_succ n f := funext fun w => by
    show ((n + 1 : ℕ) : ℤ_[p]) * f w = (n : ℤ_[p]) * f w + f w
    push_cast; ring
  add_comm f g := funext fun w => add_comm (f w) (g w)
  mul := mul
  left_distrib := ncSeries_mul_add
  right_distrib := ncSeries_add_mul
  zero_mul f := funext fun w => ncSeries_zero_mul_apply f w
  mul_zero f := funext fun w => ncSeries_mul_zero_apply f w
  mul_assoc := ncSeries_mul_assoc
  one := one
  one_mul := ncSeries_one_mul
  mul_one := ncSeries_mul_one
  natCast n := smul (n : ℤ_[p]) one
  natCast_zero := funext fun w => by
    show smul ((0 : ℕ) : ℤ_[p]) one w = tZero w
    simp [smul, tZero]
  natCast_succ n := funext fun w => by
    show smul ((n + 1 : ℕ) : ℤ_[p]) one w = add (smul (n : ℤ_[p]) one) one w
    simp only [smul, add]; push_cast; ring
  npow n f := npow f n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  neg := neg
  zsmul z f := smul (z : ℤ_[p]) f
  zsmul_zero' f := funext fun w => by
    show ((0 : ℤ) : ℤ_[p]) * f w = tZero w
    simp [tZero]
  zsmul_succ' n f := funext fun w => by
    show ((Int.ofNat n.succ : ℤ) : ℤ_[p]) * f w = ((Int.ofNat n : ℤ) : ℤ_[p]) * f w + f w
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n f := funext fun w => by
    show ((Int.negSucc n : ℤ) : ℤ_[p]) * f w = -((((n.succ : ℕ) : ℤ) : ℤ_[p]) * f w)
    simp only [Int.cast_negSucc]; push_cast; ring
  neg_add_cancel f := funext fun w => neg_add_cancel (f w)
  intCast z := smul (z : ℤ_[p]) one
  intCast_ofNat n := funext fun w => by
    show smul (((n : ℤ)) : ℤ_[p]) one w = smul (n : ℤ_[p]) one w
    simp
  intCast_negSucc n := funext fun w => by
    show smul ((Int.negSucc n : ℤ) : ℤ_[p]) one w = neg (smul ((n + 1 : ℕ) : ℤ_[p]) one) w
    simp only [smul, neg, Int.cast_negSucc]; push_cast; ring

attribute [local instance] trRingInst

end NoncommPadicPowerSeries

end

end TameKummerData
