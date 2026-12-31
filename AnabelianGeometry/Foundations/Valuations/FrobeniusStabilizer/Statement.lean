import Mathlib
import AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G

def InertiaFixesConstants : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g : HE.GK K)
    (s : ValuationSubring (HE.Cl K)), HE.InertAt g s → ∀ c ∈ HE.kSet (K := K) p, g c = c

end G
end PadicSections

end
