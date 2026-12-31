import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions
import AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Statements

noncomputable section

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open HR Polynomial

variable (l : ℕ) [Fact l.Prime]

def PadicCyclotomicIntegers (N : ℕ) : Subring (PadicAlgCl l) :=
  Subring.closure (Set.range ((algebraMap ℚ_[l] (PadicAlgCl l)).comp PadicInt.Coe.ringHom) ∪
    {x | x ^ N = 1})

variable {H : Type} [Group H] [TopologicalSpace H]

end VirtualEigenvalueFunctions₂
end G
end PadicSections

end
