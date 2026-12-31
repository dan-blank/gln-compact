import AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace TeichmullerPowerSums

open Polynomial KummerReductionSourceData
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

local notation "𝕂" => PadicAlgCl p
local notation "kb" => AlgebraicClosure k

end TeichmullerPowerSums
end Hzk
end G
end PadicSections
