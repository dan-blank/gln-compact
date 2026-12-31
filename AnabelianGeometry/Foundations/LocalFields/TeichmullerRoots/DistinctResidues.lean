import Mathlib
import AnabelianGeometry.Foundations.LocalFields.TeichmullerRoots.DifferenceDivides

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerDistinctResidues

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT TeichmullerDifferenceDivides Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

local notation "𝕂" => PadicAlgCl p

end TeichmullerDistinctResidues
end G
end PadicSections
