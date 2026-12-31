import Mathlib
import AnabelianGeometry.Foundations.Curves.TowerPoints.ResiduePoints

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTowerPoints

open B HR GenusZeroSpecialisation Fin0

def N9 (i : HE.Cl ℚ) : Set (HE.Cl ℚ) :=
  {i, -i, 1 + i, 1 - i, (1 + i) / 2, (1 - i) / 2, -1, 2, 2⁻¹}

def HoldsOverGaussianField (X : HE.Cl ℚ → Subgroup (HE.GK ℚ) → Prop) : Prop :=
  ∀ (i : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), i ^ 2 = -1 → (∀ g, g ∈ W ↔ g i = i) → X i W

end TwoAdicTowerPoints
end G
end PadicSections
