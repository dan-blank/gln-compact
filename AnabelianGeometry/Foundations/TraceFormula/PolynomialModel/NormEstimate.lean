import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.FrobeniusSum
import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerCongruence
import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.EvaluationSum
import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.Points

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace EvalNormFactor

open Polynomial KummerReductionSourceData PadicNormCongruence TeichmullerPowerSums WordOperatorPolynomial FrobeniusInvariantSum TeichmullerCongruence RootsOfUnityEvalSum RationalPointsBijection
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

end EvalNormFactor
end Hzk
end G
end PadicSections
