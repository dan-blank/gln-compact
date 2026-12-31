import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.GaloisRestriction

noncomputable section

namespace PadicSections
namespace G
namespace OpenSubgroupFixedField

open NormalSubfieldRestriction

variable {L A : Type} [Field L] [Field A] [Algebra L A]

def eqv {E F : IntermediateField L A} (X : IntermediateField L E) (Y : IntermediateField L F)
    (hXY : ∀ x : A, (∃ h : x ∈ E, (⟨x, h⟩ : E) ∈ X) ↔ (∃ h : x ∈ F, (⟨x, h⟩ : F) ∈ Y)) :
    X ≃ₐ[L] Y where
  toFun a := ⟨⟨a.1.1, ((hXY a.1.1).1 ⟨a.1.2, a.2⟩).1⟩, ((hXY a.1.1).1 ⟨a.1.2, a.2⟩).2⟩
  invFun b := ⟨⟨b.1.1, ((hXY b.1.1).2 ⟨b.1.2, b.2⟩).1⟩, ((hXY b.1.1).2 ⟨b.1.2, b.2⟩).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {E F : IntermediateField L A} (hle : F ≤ E) [IsGalois L E] [Normal L F]

end OpenSubgroupFixedField
end G
end PadicSections

end
