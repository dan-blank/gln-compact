import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurveAddition.SymmetricSumRegional

theorem TateCurve.symAdd_sum_regional {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] {q : K} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ∀ u' v' : K, TateCurve.ExpansionRegion q u' v' →
      (TateCurve.pointX q (u' * v') + TateCurve.pointX q (u' * v'⁻¹)) * (TateCurve.pointX q u' - TateCurve.pointX q v') ^ 2 =
        TateCurve.symSumNum q (TateCurve.pointX q u') (TateCurve.pointX q v') := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_symAdd_sum_regional.solution
