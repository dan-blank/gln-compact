import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurveAddition.PointHomomorphism

open TateCurve WeierstrassCurve.Affine
open scoped NNReal

universe u in

theorem TateCurve.point_mul_eq_add_of_norm_le_one
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [DecidableEq K] [IsAlgClosed K]
    {q : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) {v w : K} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hqvw : ‖q‖ < ‖v * w‖) (hv1 : v ≠ 1) (hw1 : w ≠ 1) (hvw : v * w ≠ 1)
    (h₁ : (curve q).toAffine.Nonsingular (pointX q (v * w)) (pointY q (v * w)))
    (h₂ : (curve q).toAffine.Nonsingular (pointX q v) (pointY q v))
    (h₃ : (curve q).toAffine.Nonsingular (pointX q w) (pointY q w)) :
    (Point.some (pointX q (v * w)) (pointY q (v * w)) h₁ : (curve q).toAffine.Point)
      = Point.some (pointX q v) (pointY q v) h₂ + Point.some (pointX q w) (pointY q w) h₃ := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_point_mul_eq_add_of_norm_le_one.solution
