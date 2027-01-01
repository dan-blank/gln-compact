import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.RegularFlatLocalAscent


universe u

open Polynomial

theorem isRegularRing_polynomial_of_isRegularRing
    (R : Type u) [CommRing R] [IsRegularRing R] :
    IsRegularRing (Polynomial R) := by
  intros; apply _root_.Polynomial.isRegularRing_of_isRegularRing <;> assumption

theorem isRegularRing_mvPolynomial_fin₂
    (k : Type u) [Field k] (n : ℕ) :
    IsRegularRing (MvPolynomial (Fin n) k) := inferInstance
