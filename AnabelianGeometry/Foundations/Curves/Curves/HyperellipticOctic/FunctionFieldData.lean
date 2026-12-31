import AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit
import AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.LimitPointCount

noncomputable section

namespace PadicSections
namespace K

open H

structure OcticCurveData where
  F : Type
  [fld : Field F]
  [alg : Algebra TOm F]
  C : KCurve TOm F H.tf
  lift : (TOm ≃ₐ[ℚ] TOm) → B.ConstantPreservingAut₃ TOm F
  hlift : ∀ σ, C.Lifts σ.toRingEquiv (lift σ).σ
  act : (TOm ≃ₐ[ℚ] TOm) →* AddMonoid.End (B.Pic TOm F)
  hact : ∀ σ z, act σ z = B.Pic.push (lift σ) z

attribute [instance] OcticCurveData.fld OcticCurveData.alg

def OcticCurveData.D (T : OcticCurveData) : JacobianGaloisData (B.Pic TOm T.F) := ⟨T.C.kap, T.act⟩

end K
end PadicSections

end
