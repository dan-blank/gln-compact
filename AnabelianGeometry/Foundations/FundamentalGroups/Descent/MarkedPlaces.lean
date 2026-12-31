import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace LabelledPlacesSnoc

open B FrattiniFrame TowerRestriction

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem above_comap (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (W₁ : towerPlace k L A l S₁)
    (W₀ : towerPlace k L A l S₀) (h : Above k L A l W₁ W₀) :
    W₁.1.comap (algebraMap L _) = W₀.1.comap (algebraMap L _) := by
  ext z
  simp only [ValuationSubring.mem_comap]
  exact h (algebraMap L _ z) (algebraMap L _ z)
    ((IntermediateField.coe_algebraMap_apply _ z).trans (IntermediateField.coe_algebraMap_apply _ z).symm)

end LabelledPlacesSnoc
end G
end PadicSections
