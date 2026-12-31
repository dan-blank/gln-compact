import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.Surjectivity
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerMonotone

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra

variable (H : Subgroup (towerGaloisGroup₂ k L A l S))

theorem unramifiedTower_le_layerTower :
    twT k (towerLayerField H) A l ∅ ≤ twT k (towerLayerField H) A l (layerPlaces₂ H) :=
  twT_mono₂ (k := k) (L := towerLayerField H) (A := A) l (Set.empty_subset _)

abbrev unramifiedSubtowerAlgebra : Algebra (twT k (towerLayerField H) A l ∅) (twT k (towerLayerField H) A l (layerPlaces₂ H)) :=
  (IntermediateField.inclusion (unramifiedTower_le_layerTower H)).toRingHom.toAlgebra

attribute [local instance high] unramifiedSubtowerAlgebra

theorem coe_unramifiedTower_to_layerTower (y : twT k (towerLayerField H) A l ∅) :
    ((algebraMap (twT k (towerLayerField H) A l ∅) (twT k (towerLayerField H) A l (layerPlaces₂ H)) y :
      twT k (towerLayerField H) A l (layerPlaces₂ H)) : A) = (y : A) := by
  rw [RingHom.algebraMap_toAlgebra]
  exact IntermediateField.coe_inclusion (unramifiedTower_le_layerTower H) y

abbrev layerSMulUnramifiedTower : SMul (towerLayerField H) (twT k (towerLayerField H) A l ∅) := (layerTowerAlgebra H ∅).toSMul
abbrev unramifiedSMulLayerTower : SMul (twT k (towerLayerField H) A l ∅) (twT k (towerLayerField H) A l (layerPlaces₂ H)) :=
  (unramifiedSubtowerAlgebra H).toSMul
abbrev layerSMulLayerTower : SMul (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H)) :=
  (layerTowerAlgebra H (layerPlaces₂ H)).toSMul

attribute [local instance high] layerSMulUnramifiedTower unramifiedSMulLayerTower layerSMulLayerTower

theorem isScalarTower_unramifiedTower_layerTower :
    IsScalarTower (towerLayerField H) (twT k (towerLayerField H) A l ∅) (twT k (towerLayerField H) A l (layerPlaces₂ H)) := by
  refine @IsScalarTower.of_algebraMap_eq (towerLayerField H) (twT k (towerLayerField H) A l ∅)
    (twT k (towerLayerField H) A l (layerPlaces₂ H)) _ _ _ (layerTowerAlgebra H ∅) (unramifiedSubtowerAlgebra H)
    (layerTowerAlgebra H (layerPlaces₂ H)) fun c => Subtype.ext ?_
  rw [coe_unramifiedTower_to_layerTower, coe_algebraMap_layer_tower, coe_algebraMap_layer_tower]

attribute [local instance] isScalarTower_unramifiedTower_layerTower

theorem normal_unramifiedTower₂ : Normal (towerLayerField H) (twT k (towerLayerField H) A l ∅) :=
  (isGalois_proLTower k (towerLayerField H) A l ∅).to_normal

theorem normal_layerTower : Normal (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H)) :=
  (isGalois_proLTower k (towerLayerField H) A l (layerPlaces₂ H)).to_normal

attribute [local instance] normal_unramifiedTower₂ normal_layerTower

end G
end PadicSections

end
