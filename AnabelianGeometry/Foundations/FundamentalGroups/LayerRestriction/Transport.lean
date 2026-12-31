import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer
import AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.LayerFunctionField
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerMonotone
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

section LayerTowerTransport

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra

abbrev layerTowerAlgebra (H : Subgroup (towerGaloisGroup₂ k L A l S)) (S' : Set (HPlace k (towerLayerField H))) :
    Algebra (towerLayerField H) (twT k (towerLayerField H) A l S') := (twT k (towerLayerField H) A l S').algebra

attribute [local instance high] layerTowerAlgebra

theorem coe_algebraMap_layer_tower (H : Subgroup (towerGaloisGroup₂ k L A l S)) (S' : Set (HPlace k (towerLayerField H)))
    (c : towerLayerField H) :
    ((algebraMap (towerLayerField H) (twT k (towerLayerField H) A l S') c : twT k (towerLayerField H) A l S') : A) =
      ((c : twT k L A l S) : A) := by
  rw [IntermediateField.coe_algebraMap_apply, layerAmbientAlgebra, RingHom.algebraMap_toAlgebra,
    RingHom.comp_apply]
  simp

variable (H : Subgroup (towerGaloisGroup₂ k L A l S))

end LayerTowerTransport

end G
end PadicSections

end
