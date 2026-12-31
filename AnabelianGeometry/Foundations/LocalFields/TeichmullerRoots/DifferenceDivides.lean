import Mathlib
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerPowerSums

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerDifferenceDivides

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

local notation "𝕂" => PadicAlgCl p

end TeichmullerDifferenceDivides
end G
end PadicSections
