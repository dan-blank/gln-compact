import Mathlib
import AnabelianGeometry.Foundations.Curves.ChartReadings.PointDescent
import AnabelianGeometry.Foundations.Curves.ModelCharts.SameResidue
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsF
variable {K L : Type} [Field K] [Field L] [Algebra K L]
def pointCastCurveEq {W₁ W₂ : WeierstrassCurve.Affine L} (h : W₁ = W₂) (P : W₁.Point) : W₂.Point := h ▸ P
theorem pointCastCurveEq_add {W₁ W₂ : WeierstrassCurve.Affine L} (h : W₁ = W₂) (P Q : W₁.Point) :
    pointCastCurveEq h (P + Q) = pointCastCurveEq h P + pointCastCurveEq h Q := by subst h; rfl
theorem legendre_baseChange_eq (a : K) : (LegendreAffineCurve a).baseChange L = LegendreAffineCurve (algebraMap K L a) := legendre_map_ringHom (algebraMap K L) a
end PXsF
end PadicSections.G.LocalCurveModels
