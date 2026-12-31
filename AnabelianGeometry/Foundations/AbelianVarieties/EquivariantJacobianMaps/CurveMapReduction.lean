import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.Defs
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsTransposeCurveMap {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (C C' : Cv k Ω) (T T' : ThetaVarietyData k Ω)
    (i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)) (v : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T') (π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (n : ℤ) : Prop :=
  Mor k C' T π ∧ π C'.inf = 0 ∧ n ≠ 0 ∧
    ∀ (a : T.M) (X' : T'.M), n • v (ZarhinThetaJacobians.cl T a) = ZarhinThetaJacobians.cl T' X' ↔ HasThetaPullbackDatum C' T π a (i' X' : C'.Dv)

end PadicSections.G.Mv
