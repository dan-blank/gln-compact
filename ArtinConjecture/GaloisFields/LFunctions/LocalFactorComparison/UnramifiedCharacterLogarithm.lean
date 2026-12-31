import ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.TwistedFunctionalEquation
import ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.VerticalShift
import ArtinConjecture.GaloisFields.Statements.BaseChange.HeckeApproximation
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open Complex ArtinGalois.Par NumberField Filter
open LocalCorrespondence (lf WD)
open scoped Classical

lemma log_q_pos (x : LocalCorrespondence.LF) : 0 < Real.log (x.q : ℝ) :=
  Real.log_pos (by exact_mod_cast ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt x)

lemma log_q_ne (x : LocalCorrespondence.LF) : Complex.log (x.q : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]
  exact_mod_cast (log_q_pos x).ne'

lemma zpow_nrm {x : LocalCorrespondence.LF} (z : ℂ) (hz : z ≠ 0) (w : x.W) :
    z ^ (-LocalCorrespondence.LF.deg w) = LocalCorrespondence.LF.nrm (-(Complex.log z / Complex.log (x.q : ℂ))) w := by
  unfold LocalCorrespondence.LF.nrm
  rw [Complex.cpow_def_of_ne_zero (q_ne_zero' x)]
  have e : Complex.log (x.q : ℂ) * ((LocalCorrespondence.LF.deg w : ℂ) * -(Complex.log z / Complex.log (x.q : ℂ))) =
      ((-LocalCorrespondence.LF.deg w : ℤ) : ℂ) * Complex.log z := by
    field_simp [log_q_ne x]
    push_cast; ring
  rw [e, Complex.exp_int_mul, Complex.exp_log hz]

end ArtinGaloisProofs.LocalFactorComparisonTwist
