import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate

noncomputable section

namespace PadicSections
namespace G

open MoebiusChainField GenusZeroSpecialisation HR

def TowerPlaceHasValue {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)) (z : MarkedLineTower l a) (c : Option k) : Prop :=
  match c with
  | some c' => W.1.valuation (z - algebraMap k (MarkedLineTower l a) c') < 1
  | none => 1 < W.1.valuation z

end G
end PadicSections
