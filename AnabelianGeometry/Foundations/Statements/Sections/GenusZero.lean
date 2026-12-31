import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def SecOff {k' : Type} [Field k'] (l : ℕ) {n : ℕ} (a : Fin n → Option k')
    (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a)) : Prop :=
  ¬ twOverSet k' (RatFunc k') (ptS a) _ W.1

end HR
end G
end PadicSections
