import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.UltrametricCongruence
import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerPowerSums
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace TeichmullerCongruence

open Polynomial KummerReductionSourceData PadicNormCongruence TeichmullerPowerSums

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

local notation "𝕂" => PadicAlgCl p
local notation "kb" => AlgebraicClosure k

end TeichmullerCongruence
end Hzk
end G
end PadicSections
