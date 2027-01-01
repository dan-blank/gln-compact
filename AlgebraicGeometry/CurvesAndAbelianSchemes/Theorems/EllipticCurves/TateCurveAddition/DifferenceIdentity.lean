import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurveAddition.DifferenceIdentity

theorem TateCurve.diffHyp_unconditional {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [DecidableEq K] [IsAlgClosed K] {q : K} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    TateCurve.DiffHyp q := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_diffHyp_unconditional.solution
