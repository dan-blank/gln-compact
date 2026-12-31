import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open B HR

def Off {K : Type} [Field K] (S : Set (ValuationSubring K)) (u : ValuationSubring (HE.Cl K)) : Prop :=
  u ≠ ⊤ ∧ HE.below u ∉ S

end UnramifiedTowerFamily
end G
end PadicSections
