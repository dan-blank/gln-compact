import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.CurveOfPerfectField
namespace FermatProofs.S_AlgebraicCurve_isCurveOver_of_isAlgClosed_of_transcendental


open AlgebraicCurve

theorem solution
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] :
    IsCurveOver K F := by

  exact isCurveOver_of_transcendental_of_perfectField hx inferInstance
end S_AlgebraicCurve_isCurveOver_of_isAlgClosed_of_transcendental
end FermatProofs
section

open AlgebraicCurve hiding isCurveOver_of_transcendental

theorem AlgebraicCurve.isCurveOver_of_isAlgClosed_of_transcendental
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] :
    IsCurveOver K F := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_isCurveOver_of_isAlgClosed_of_transcendental.solution
end
