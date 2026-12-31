import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

def divisorOfFunction (hF : IsFunField k F) (f : F) : HDiv k F :=
  haveI := Classical.propDecidable (f ≠ 0)
  if h : f ≠ 0 then Classical.choose ((PadicSections.V.CBaseT_base k F hF).2.2.1 f h) else 0

theorem absDivisorC_spec (hF : IsFunField k F) {f : F} (hf : f ≠ 0) :
    IsDivOf k F f (divisorOfFunction hF f) := by
  unfold divisorOfFunction
  rw [dif_pos hf]
  exact Classical.choose_spec ((PadicSections.V.CBaseT_base k F hF).2.2.1 f hf)

end G
end PadicSections

end
