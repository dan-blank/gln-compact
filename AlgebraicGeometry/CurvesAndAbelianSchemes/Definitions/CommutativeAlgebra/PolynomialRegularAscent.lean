import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.RegularFlatLocalAscent
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.StandardSmoothRegularStalks

set_option maxHeartbeats 800000

universe u

open Polynomial

theorem isRegularRing_polynomial_of_isRegularRing
    (R : Type u) [CommRing R] [IsRegularRing R] :
    IsRegularRing (Polynomial R) := inferInstance

theorem isRegularRing_mvPolynomial_fin₂
    (k : Type u) [Field k] (n : ℕ) :
    IsRegularRing (MvPolynomial (Fin n) k) := inferInstance
