import Mathlib
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import AnabelianGeometry.Foundations.Curves.NetClassMap.Defs
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.RiemannRochResidueMaps

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

def MovingDivisor {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ} (z : Fin N → F →ₐ[k] K₁) (W₁ : HDiv k F)
    (P : HPlace k K₁) : HDiv k F :=
  ∑ j, VPt (z j) P - W₁

end G
end PadicSections

end
