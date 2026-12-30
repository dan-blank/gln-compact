import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurveEquation.DefectCoefficientsVanish
attribute [-simp] TateCurve.tent_one TateCurve.zpowSubInv_zero TateCurve.tent_zero TateCurve.Fz_zero

open TateCurve
open scoped NNReal
theorem TateCurve.defectCoeff_eq_zero {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] {u : K} (hu0 : u ≠ 0) (hu1 : u ≠ 1) {N : ℕ} (hN : 0 < N) : defectCoeff u N = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_defectCoeff_eq_zero.solution
