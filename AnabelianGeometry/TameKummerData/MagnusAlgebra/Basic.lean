import AnabelianGeometry.TameKummerData.FreeProPTower

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def tZero : NoncommPadicPowerSeries p ι := fun _ => 0

end NoncommPadicPowerSeries

end

end TameKummerData
