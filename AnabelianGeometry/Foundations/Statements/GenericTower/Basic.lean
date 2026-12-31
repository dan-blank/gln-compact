import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

section Seams

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def fixedPlacesOfTowerAut {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S) : Set (HPlace k L) :=
  {V | ∀ x y : L, ph (algebraMap L _ x) = algebraMap L _ y → (x ∈ V.1 ↔ y ∈ V.1)}

abbrev towerLayerField {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Type :=
  IntermediateField.fixedField H

def layerConstantAlgebra {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Algebra k (towerLayerField H) :=
  RingHom.toAlgebra ((algebraMap L (towerLayerField H)).comp (algebraMap k L))

end Seams

section MatchRestrictionToLayer

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def layerAmbientAlgebra {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Algebra (towerLayerField H) A :=
  RingHom.toAlgebra ((twT k L A l S).val.toRingHom.comp (IntermediateField.fixedField H).val.toRingHom)

end MatchRestrictionToLayer


end G
end PadicSections

end
