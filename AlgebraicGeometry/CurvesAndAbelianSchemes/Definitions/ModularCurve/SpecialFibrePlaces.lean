import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.QAdicPlaceReduction
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.ModuliSpecialization
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.NonzeroOfOrderZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.Constants

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

noncomputable section

open AlgebraicCurve Polynomial

namespace ModularCurve

section Generators

variable (K : Type*) [Field K] (N : ℕ) [NeZero N]

def jGeomGen : modularFunctionFieldC K N := ⟨jExpansionOverField K, jExpansionOverField_mem K N⟩

def jNGeomGen : modularFunctionFieldC K N := ⟨jExpansionAtQPowOverField K N, jExpansionAtQPowOverField_mem K N⟩

@[simp] theorem coe_jGeomGen : ((jGeomGen K N : modularFunctionFieldC K N) : LaurentSeries K)
    = jExpansionOverField K := rfl

@[simp] theorem coe_jNGeomGen :
    ((jNGeomGen K N : modularFunctionFieldC K N) : LaurentSeries K) = jExpansionAtQPowOverField K N := rfl

end Generators

end ModularCurve
