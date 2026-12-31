import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open LocalCorrespondence

variable {x : LF} {n : ℕ}

lemma q_ne_zero (x : LF) : (x.q : ℂ) ≠ 0 := by
  have h : x.q ≠ 0 := by
    unfold LF.q
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact x.v.ne_bot
  exact_mod_cast h

lemma nrm_mul (z s : ℂ) (w : x.W) : LF.nrm z w * LF.nrm s w = LF.nrm (z + s) w := by
  unfold LF.nrm
  rw [← Complex.cpow_add _ _ (q_ne_zero x)]
  ring_nf

lemma nrm_deg0 (z : ℂ) (w : x.W) (h : LF.deg w = 0) : LF.nrm z w = 1 := by
  unfold LF.nrm; simp [h]

end ArtinGaloisProofs.LocalFactorComparisonTwist
