import AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.AbsoluteForm.CharacterNormalisedAtPlace

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField Polynomial NumberFieldCase₂.W
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} {c : k}
theorem pt_tr (tr : Transcendental k t) : Algebra.trdeg k k⟮t⟯ = 1 := by
  rw [← (RatFunc.algEquivOfTranscendental t tr).trdeg_eq, ← trdeg_add_eq k (Polynomial k),
    trdeg_eq_zero_iff.2 (IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial k))), add_zero, Polynomial.trdeg_of_isDomain]
end
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {t : Ω} [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] {V : ValuationSubring Ω}
end ProPGrothendieck.FourPuncturedLine
