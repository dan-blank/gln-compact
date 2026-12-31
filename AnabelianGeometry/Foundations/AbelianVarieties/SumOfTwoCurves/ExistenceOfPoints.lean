import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.IdentitySpecialization
import AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.Main
import AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.PointFieldFinitelyGenerated
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.AutomorphyFactorRational

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem SumOfTwoCurvesPointExistence.rpU (hJ8 : J8) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {s : Sp Ω} (hs : s.IsSpecializationOver (k0 K k Ω))
    {u u' : ValuationSubring C.F} {rd : u →+* C.F} {rd' : u' →+* C.F} {rp rp' : C.CurvePlace₂ → C.CurvePlace₂}
    (h1 : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) (h2 : C.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp') : rp = rp' := by
  funext V
  have a := ((hJ8 p K k Ω hp hU C hC s u rd rp hs h1).1 V (rp V)).mp rfl
  exact (((hJ8 p K k Ω hp hU C hC s u' rd' rp' hs h2).1 V (rp V)).mpr a).symm

theorem SumOfTwoCurvesPointExistence.alg {G : Type} [AddCommGroup G] (a b X : G) (h : a + -b = X) :
    b = a + -X := by rw [← h]; abel

theorem SumOfTwoCurvesPointExistence.eq_add_of_neg_add_eq_left {G : Type} [AddCommGroup G] (a b X : G) (h : -a + b = X) :
    b = a + X := by rw [← h]; abel

end PadicSections.G.Mv
