import AnabelianGeometry.TameKummerData.MagnusAlgebra.Basic
import AnabelianGeometry.TameKummerData.MagnusAlgebra.RingStructure

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem tr_mul_assoc (f g h : NoncommPadicPowerSeries p ι) : mul (mul f g) h = mul f (mul g h) := ncSeries_mul_assoc f g h
theorem tr_one_mul (f : NoncommPadicPowerSeries p ι) : mul one f = f := ncSeries_one_mul f
theorem tr_mul_one (f : NoncommPadicPowerSeries p ι) : mul f one = f := ncSeries_mul_one f
theorem tr_inv_mul {f : NoncommPadicPowerSeries p ι} (hf : f [] = 1) : mul (inv f) f = one := ncSeries_inv_mul_cancel hf
end NoncommPadicPowerSeries

end

end TameKummerData
