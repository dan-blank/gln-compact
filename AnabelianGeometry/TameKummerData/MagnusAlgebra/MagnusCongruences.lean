import AnabelianGeometry.TameKummerData.MagnusAlgebra.Ring

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type}

variable [DecidableEq ι]

def tsM (L : List (ι × Bool)) : NoncommPadicPowerSeries p ι :=
  prodL (L.map fun cb => if cb.2 then gen cb.1 else inv (gen cb.1))

end NoncommPadicPowerSeries

end

end TameKummerData
