import Mathlib
import AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzeroToPoints
import AnabelianGeometry.Foundations.Curves.FrobeniusExpansions.CoefficientFormula

noncomputable section

namespace PadicSections
namespace G
namespace TwistMatrixCoefficients
open PadicSections.B PadicSections.O PadicSections.G.TwistSeriesSums PadicSections.G.SeriesFrobeniusShift PadicSections.G.TwistValuationPowers PadicSections.G.TwistCoefficients PadicSections.G.TwistSeriesIdentity

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem hc (g pp : ℕ) (j : Fin g) (s : ℕ) (a : ℕ → k) (mon : Fin g →₀ ℕ) :
    MvPowerSeries.coeff mon (HPsEnt pp j s a) =
      if mon = Finsupp.single j (mon j) then a (pp * mon j + s) else 0 := rfl

end TwistMatrixCoefficients
end G
end PadicSections
