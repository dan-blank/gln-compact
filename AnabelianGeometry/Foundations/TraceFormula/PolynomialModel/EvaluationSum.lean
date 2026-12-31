import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerPowerSums

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace RootsOfUnityEvalSum

open Polynomial KummerReductionSourceData TeichmullerPowerSums
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

local notation "𝕂" => PadicAlgCl p

end RootsOfUnityEvalSum
end Hzk
end G
end PadicSections
