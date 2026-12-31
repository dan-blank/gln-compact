import Mathlib
import AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.PointsRanksFieldMaps

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def towerFieldConstants {ka K : Type} [Finite ka] [Field K] {l : ℕ} (E : IntermediateField K (M ka K l)) :
    Subfield E :=
  Subfield.closure {x : E | IsConstM (x : M ka K l)}

variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

end G
end PadicSections

end
