import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleIdealSheaves.ModuleInvertible
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.Dual
namespace FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_isInvertible_invModule


universe u

open CategoryTheory AlgebraicGeometry

theorem solution {X : AlgebraicGeometry.Scheme.{u}} {I : X.IdealSheafData} (hI : I.IsInvertible) :
    AlgebraicGeometry.Scheme.Modules.IsInvertible I.invModule :=
  (AlgebraicGeometry.Scheme.Modules.IsInvertible.dual
    (AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.isInvertible_module hI)).1
end S_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_isInvertible_invModule
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.isInvertible_invModule
    {X : Scheme.{u}} {I : X.IdealSheafData} (hI : I.IsInvertible) :
    Scheme.Modules.IsInvertible I.invModule := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_isInvertible_invModule.solution
end
