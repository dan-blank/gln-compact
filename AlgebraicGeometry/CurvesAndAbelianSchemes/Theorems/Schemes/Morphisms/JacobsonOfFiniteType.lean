import Mathlib
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
namespace FermatProofs.S_AlgebraicGeometry_jacobsonSpace_of_locallyOfFiniteType


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {k : Type u} [Field k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t] :
    JacobsonSpace X :=
  LocallyOfFiniteType.jacobsonSpace t
end S_AlgebraicGeometry_jacobsonSpace_of_locallyOfFiniteType
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.jacobsonSpace_of_locallyOfFiniteType
    {k : Type u} [Field k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t] :
    JacobsonSpace X := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_jacobsonSpace_of_locallyOfFiniteType.solution
end
