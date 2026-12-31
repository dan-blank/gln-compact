import Mathlib
import AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Defs
import AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.TracePowerRoots

noncomputable section

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open HR Polynomial

variable {l : ℕ} [Fact l.Prime]

instance infinite_padicAlgCl : Infinite (PadicAlgCl l) :=
  Infinite.of_injective (Nat.cast : ℕ → PadicAlgCl l) Nat.cast_injective

end VirtualEigenvalueFunctions₂
end G
end PadicSections

end
