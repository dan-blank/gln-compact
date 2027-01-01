import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.SeparatingTranscendentalPerfectField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.CurveOfSeparableTranscendental
namespace FermatProofs.S_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField

theorem solution
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F) :
    AlgebraicCurve.IsCurveOver K F := by
  obtain ⟨t, ht, htfd, htsep⟩ :=
    AlgebraicCurve.exists_separating_transcendental_of_perfectField htr hfd
  exact AlgebraicCurve.isCurveOver_of_transcendental ht htfd htsep
end S_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
end FermatProofs
section

theorem AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F) :
    AlgebraicCurve.IsCurveOver K F := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField.solution
end
