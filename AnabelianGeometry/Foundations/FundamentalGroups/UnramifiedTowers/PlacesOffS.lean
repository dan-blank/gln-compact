import Mathlib
import AnabelianGeometry.Foundations.Curves.TowerPoints.ResiduePoints

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def Off {K : Type} [Field K] (S : Set (ValuationSubring K)) (u : ValuationSubring (HE.Cl K)) : Prop :=
  u ≠ ⊤ ∧ HE.below u ∉ S

end UnramifiedTowerFamily
end G
end PadicSections
