import AnabelianGeometry.TameKummerData.MagnusAlgebra.Ring
import ForMathlib.Compatibility.MemLp

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def MagnusMonoid (p : ℕ) [Fact p.Prime] (ι : Type) : Type := NoncommPadicPowerSeries p ι

instance instMonoidMagnusMonoid : Monoid (MagnusMonoid p ι) where
  mul := fun f g => NoncommPadicPowerSeries.mul f g
  one := (NoncommPadicPowerSeries.one : NoncommPadicPowerSeries p ι)
  mul_assoc := tr_mul_assoc
  one_mul := tr_one_mul
  mul_one := tr_mul_one
  npow := fun n f => NoncommPadicPowerSeries.npow f n
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl

variable [DecidableEq ι]

end NoncommPadicPowerSeries

end

end TameKummerData
