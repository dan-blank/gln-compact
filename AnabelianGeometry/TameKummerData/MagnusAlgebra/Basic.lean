import AnabelianGeometry.TameKummerData.FreeProPTower

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def tZero : NoncommPadicPowerSeries p ι := fun _ => 0

def tEqUpTo (n : ℕ) (f g : NoncommPadicPowerSeries p ι) : Prop := ∀ u : List ι, u.length ≤ n → f u = g u

end NoncommPadicPowerSeries

end

end TameKummerData
