import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Defs
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.FrobeniusConjugates

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace IrreducibleRootsEsymm

section Main
variable {F : Type} [Field F] [Fintype F]

lemma down_map (a : F) : PreimageInBaseField (algebraMap F (AlgebraicClosure F) a) = a := by
  have h : ∃ b : F, algebraMap F (AlgebraicClosure F) b = algebraMap F (AlgebraicClosure F) a :=
    ⟨a, rfl⟩
  unfold PreimageInBaseField
  rw [dif_pos h]
  exact (algebraMap F (AlgebraicClosure F)).injective h.choose_spec

end Main

end IrreducibleRootsEsymm
end G
end PadicSections
