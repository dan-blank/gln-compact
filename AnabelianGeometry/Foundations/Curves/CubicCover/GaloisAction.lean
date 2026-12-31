import Mathlib
import AnabelianGeometry.Foundations.Curves.CubicCover.AutomorphismExtension
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.CoefficientTransport
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace ExG1CurveD

open B ExG1CurveA ExG1CurveB ExG1CurveC Polynomial HR.RatFuncPlaceTransport

variable {K : Type} [Field K]

theorem coeffAction_apply_branchFunction (θ : HE.Cl K ≃+* HE.Cl K) : tT θ (fx (HE.Cl K)) = fx (HE.Cl K) := by
  rw [fx, map_mul, map_sub, tT_X, tT_C, map_one]

def mA (g : HE.GK K) : Lc (HE.Cl K) ≃+* Lc (HE.Cl K) := eT (tT g.toRingEquiv) (coeffAction_apply_branchFunction _)

open Classical in
def cf (q : Polynomial (RatFunc (HE.Cl K))) : Finset (HE.Cl K) :=
  q.support.biUnion fun n => (q.coeff n).num.coeffs ∪ (q.coeff n).denom.coeffs

end ExG1CurveD
end G
end PadicSections
