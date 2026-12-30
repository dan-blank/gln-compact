import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse
import AnabelianGeometry.TameKummerData.MagnusAlgebra.FreeProPGroupLemmas
import AnabelianGeometry.TameKummerData.MagnusAlgebra.SubstitutionCoefficients
import AnabelianGeometry.TameKummerData.MarkedActionsRankTwo
import AnabelianGeometry.TameKummerData.MagnusAlgebra.Ring

namespace TameKummerData

noncomputable section

open Classical NoncommPadicPowerSeries S6Cusps MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

def binomialSeriesSubOne₂ (c : ℤ_[p]) (i : Fin 2) : MvPowerSeries (Fin 2) ℤ_[p] :=
  fun k => if k = Finsupp.single i (k i) ∧ 1 ≤ k i then Ring.choose c (k i) else 0

variable {D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])}

end

end TameKummerData
