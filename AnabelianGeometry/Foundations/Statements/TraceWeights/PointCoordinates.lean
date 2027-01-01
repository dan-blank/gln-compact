import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTraceWeights

open UnramifiedTowerFamily B HR
open Classical

def M2 (A : GL (Fin 2) ℤ_[2]) : Prop := ∀ i j, (2 : ℤ_[2]) ∣ (A.1 - 1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j

end TwoAdicTraceWeights
end G
end PadicSections
