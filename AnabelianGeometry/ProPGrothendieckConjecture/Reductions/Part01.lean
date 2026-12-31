import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.InertiaLifting

noncomputable section
namespace ProPGrothendieck.ProTwoSectionsEllipticCurve
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Pointwise
section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
theorem isAlgebraic_adjoin_of_transcendental₃ {t z : Ω} (ht : Transcendental κ t) (al : Algebra.IsAlgebraic κ⟮t⟯ Ω) (hz : Transcendental κ z) : Algebra.IsAlgebraic κ⟮z⟯ Ω := by
  have d : IsTranscendenceBasis κ ![t] := (show AlgebraicIndependent κ ![t] from algebraicIndependent_unique_type_iff.2 ht).isTranscendenceBasis_iff_isAlgebraic.2
    (isAlgebraic_adjoin_iff_top.1 (by rwa [Matrix.range_cons_empty]))
  have i : AlgebraicIndependent κ ![z] := algebraicIndependent_unique_type_iff.2 hz
  have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite d.cardinalMk_eq_trdeg.ge).isAlgebraic_field
  rwa [Matrix.range_cons_empty] at b
end
end ProPGrothendieck.ProTwoSectionsEllipticCurve
