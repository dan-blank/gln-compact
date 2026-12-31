import Mathlib
import AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.FibreStatements
import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerPowerSums
import AnabelianGeometry.Foundations.Valuations.NewtonBounds.Defs

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerDifferenceDivides

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

local notation "𝕂" => PadicAlgCl p

end TeichmullerDifferenceDivides
end G
end PadicSections
