import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlaceEvaluation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.RatFuncPlaceAtInfinity
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.RatFuncPlaceClassification
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RationalFunctionField.NonfinitePlaceDegree
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic
namespace FermatProofs.S_AlgebraicCurve_RationalFunctionField_deg_placeInfty

open IsDedekindDomain AlgebraicCurve AlgebraicCurve.RationalFunctionField

theorem solution (K : Type*) [Field K] [DecidableEq (RatFunc K)] : (placeInfty K).deg = 1 :=
  AlgebraicCurve.RationalFunctionField.deg_eq_one_of_forall_ne_ofHeightOneSpectrum (placeInfty K)
    (AlgebraicCurve.RationalFunctionField.placeInfty_ne_ofHeightOneSpectrum K)
end S_AlgebraicCurve_RationalFunctionField_deg_placeInfty
end FermatProofs
section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField
theorem AlgebraicCurve.RationalFunctionField.deg_placeInfty (K : Type*) [Field K] [DecidableEq (RatFunc K)] : (placeInfty K).deg = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_RationalFunctionField_deg_placeInfty.solution
end
