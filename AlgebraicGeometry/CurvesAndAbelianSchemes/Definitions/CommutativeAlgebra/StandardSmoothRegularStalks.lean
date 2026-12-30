import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.SmoothAlgebraRegularStalks

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

universe u

theorem isRegularLocalRing_atPrime_of_isPrincipalIdealRing
    (A : Type*) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    (p : Ideal A) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have : IsDedekindDomain A := inferInstance
  have : IsRegularRing A := inferInstance
  exact IsRegularRing.isRegularLocalRing_localization p

theorem isRegularLocalRing_atPrime_polynomial_field
    (k : Type*) [Field k] (p : Ideal (Polynomial k)) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) :=
  isRegularLocalRing_atPrime_of_isPrincipalIdealRing
    (Polynomial k) p
