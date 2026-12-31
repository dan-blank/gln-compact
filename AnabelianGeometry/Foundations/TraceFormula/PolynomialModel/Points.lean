import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.ValuationRingUnique
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace RationalPointsBijection

open Polynomial PointValuationRing ValuationRingUniqueness KummerReductionSourceData

variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]

local notation "ι" => algebraMap k[X] (RatFunc k)

end RationalPointsBijection
end Hzk
end G
end PadicSections
