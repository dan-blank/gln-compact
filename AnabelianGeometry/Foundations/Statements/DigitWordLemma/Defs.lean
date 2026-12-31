import AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ExistenceStatement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

abbrev Wkk (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) : Type := PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ

end Hzk
end G
end PadicSections
