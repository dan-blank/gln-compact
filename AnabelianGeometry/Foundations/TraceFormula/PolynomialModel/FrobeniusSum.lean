import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.UltrametricCongruence
import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerPowerSums
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusInvariantSum

open Polynomial KummerReductionSourceData PadicNormCongruence TeichmullerPowerSums
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

end FrobeniusInvariantSum
end Hzk
end G
end PadicSections
