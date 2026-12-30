import AnabelianGeometry.TameKummerData.MagnusAlgebra.MagnusCongruences

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι κ μ : Type} [Fintype ι]

open Classical in
def tsW (ι : Type) [Fintype ι] (N : ℕ) : Finset (List ι) :=
  (Finset.range (N + 1)).biUnion fun l => Finset.univ.image fun v : Fin l → ι => List.ofFn v

def tsP (img : ι → NoncommPadicPowerSeries p κ) (u : List ι) : NoncommPadicPowerSeries p κ := prodL (u.map fun c => aug (img c))

end NoncommPadicPowerSeries

end

end TameKummerData
