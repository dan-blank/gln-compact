import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.LocalForms
import AnabelianGeometry.Foundations.Adeles.RayClassFiniteness.IdeleQuotient

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_localUnitIdeleOfResidue (v : B.HPlace ka K) (r : (PlaceResidueField ka K v)ˣ) (w : B.HPlace ka K) :
    w.1.valuation (((localUnitIdeleOfResidue v r : Ide ka K) : B.HPlace ka K → Kˣ) w : K) = 1 := by
  by_cases hw : w = v
  · subst hw
    simp only [localUnitIdeleOfResidue, Function.update_self, Units.val_mk0]
    exact valuation_resLift_unit w r
  · simp [localUnitIdeleOfResidue, Function.update_of_ne hw]

end FunctionFieldLFunctionRoots
end G
end PadicSections
