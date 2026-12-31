import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FrobeniusGaloisGroup

noncomputable section

namespace PadicSections
namespace G

variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)

omit [Field ka] [Algebra ka K] in
theorem absDeg_const_mem_M {x : AlgebraicClosure K}
    (hx : x ∈ constSet ka (AlgebraicClosure K)) : x ∈ M ka K l := by
  have h1 : x ∈ ConstantFieldCompositum₃ ka K := IntermediateField.subset_adjoin _ _ hx
  exact (proL ka K l).algebraMap_mem ⟨x, h1⟩

end G
end PadicSections

end
