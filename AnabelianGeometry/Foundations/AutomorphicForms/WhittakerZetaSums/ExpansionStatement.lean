import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def localUnitIdeleOfResidue (v : B.HPlace ka K) (r : (PlaceResidueField ka K v)ˣ) : Ide ka K :=
  ⟨Function.update 1 v (Units.mk0 (resLift v (r : PlaceResidueField ka K v)) (resLift_ne_zero v r)),
    (Set.finite_singleton v).subset fun w hw => by
      by_contra h
      simp only [Set.mem_singleton_iff] at h
      exact hw (by simp [Function.update_of_ne h])⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
