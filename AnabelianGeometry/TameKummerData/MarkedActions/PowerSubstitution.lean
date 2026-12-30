import AnabelianGeometry.TameKummerData.MarkedActions.CommutativeImage
import AnabelianGeometry.TameKummerData.PowerSeriesIntegrality.Basic

namespace TameKummerData

noncomputable section

open Classical NoncommPadicPowerSeries S6Cusps MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

abbrev mapSeriesToPadic : MvPowerSeries (Fin 2) ℤ_[p] →+* PadicBivariateSeries p := MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p])

def separateVarSubst (u v F : MvPowerSeries (Fin 2) ℤ_[p]) : MvPowerSeries (Fin 2) ℤ_[p] :=
  fun k => ∑ n ∈ Finset.Iic k, coeff n F * coeff k (u ^ (n 0) * v ^ (n 1))

def padicIntPowerSubst (c : ℤ_[p]) (F : MvPowerSeries (Fin 2) ℤ_[p]) : MvPowerSeries (Fin 2) ℤ_[p] :=
  separateVarSubst (binomialSeriesSubOne₂ c 0) (binomialSeriesSubOne₂ c 1) F

variable {D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])}

end

end TameKummerData
