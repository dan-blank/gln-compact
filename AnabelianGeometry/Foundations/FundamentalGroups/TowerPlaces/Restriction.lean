import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem ptAvgLe {H N : Subgroup (towerGaloisGroup₂ k L A l S)} (hNH : N ≤ H) :
    IntermediateField.fixedField H ≤ IntermediateField.fixedField N := fun y hy =>
  (IntermediateField.mem_fixedField_iff _ _).mpr fun n hn =>
    (IntermediateField.mem_fixedField_iff _ _).mp hy n (hNH hn)

def ptAvgIncl {H N : Subgroup (towerGaloisGroup₂ k L A l S)} (hNH : N ≤ H) : towerLayerField H →+* towerLayerField N :=
  (IntermediateField.inclusion (ptAvgLe hNH)).toRingHom

end G
end PadicSections
