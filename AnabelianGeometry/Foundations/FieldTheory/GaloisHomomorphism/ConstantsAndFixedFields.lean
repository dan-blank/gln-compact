import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionAutomorphisms

open HE

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem alg_mem (F : IntermediateField (ConstantFieldCompositum₃ ka K) (Cl K)) (x : K) : algebraMap K (Cl K) x ∈ F :=
  F.algebraMap_mem (⟨algebraMap K (Cl K) x, (ConstantFieldCompositum₃ ka K).algebraMap_mem x⟩ : ConstantFieldCompositum₃ ka K)

end ConstantExtensionAutomorphisms
end G
end PadicSections
