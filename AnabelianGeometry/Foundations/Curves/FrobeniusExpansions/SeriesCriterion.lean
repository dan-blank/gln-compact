import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

noncomputable section

namespace PadicSections
namespace G
namespace TwistSeriesSums
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem vc (V : HPlace k F) (c : k) : V.1.valuation (algebraMap k F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

end TwistSeriesSums
end G
end PadicSections
