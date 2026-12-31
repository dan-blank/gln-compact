import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

universe u

namespace PadicSections
namespace V

open B

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

def ExistsUniformizerAnyField : Prop :=
  ∀ (K F : Type u) [Field K] [Field F] [Algebra K F], IsFunField K F →
    ∀ P : HPlace K F, ∃ t : F, IsUnif P t

end V
end PadicSections
