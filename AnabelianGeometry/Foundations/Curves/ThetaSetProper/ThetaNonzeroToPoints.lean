import Mathlib
import AnabelianGeometry.Foundations.Curves.NonspecialDivisorExpansions.LocalData
import AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzero

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def HValAt (V : HPlace k F) (f : F) (c : k) : Prop :=
  V.1.valuation (f - algebraMap k F c) < 1

end G
end PadicSections

end
