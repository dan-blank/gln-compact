import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Statements

namespace PadicSections
namespace G

theorem mem_proL_of_mem_constantFieldCompositum {ka K : Type} [Finite ka] [Field K] (l : ℕ) {x : AlgebraicClosure K}
    (hx : x ∈ ConstantFieldCompositum₃ ka K) : x ∈ M ka K l := by
  rw [IntermediateField.mem_restrictScalars]
  simpa using (proL ka K l).algebraMap_mem ⟨x, hx⟩

end G
end PadicSections
