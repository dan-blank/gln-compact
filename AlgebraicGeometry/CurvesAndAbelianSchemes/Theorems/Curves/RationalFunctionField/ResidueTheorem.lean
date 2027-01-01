import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.AlgebraicCurves.ResidueTheoremRationalFunctions

theorem AlgebraicCurve.residueTheoremK_ratFunc_of_isAlgClosed
    (K : Type*) [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar K (RatFunc K)]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := RatFunc K)]
    [∀ v : AlgebraicCurve.Place K (RatFunc K), v.DCoordGenerates] :
    AlgebraicCurve.ResidueTheoremK K (RatFunc K) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.solution
