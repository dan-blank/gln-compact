import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Places.OrderOfNegation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlacesOverDVR

theorem FermatLemmas.Dup.AlgebraicCurve.Place.ord_neg {K F : Type*} [Field K] [Field F] [Algebra K F] (v : AlgebraicCurve.Place K F) (f : F) :
    v.ord (-f) = v.ord f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_ord_neg.solution
#p2m_type_eq_warn FermatLemmas.Dup.AlgebraicCurve.Place.ord_neg AlgebraicCurve.Place.ord_neg
