import ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness
set_option autoImplicit false
open LocalCorrespondence (WD)
noncomputable section
namespace ArtinGaloisProofs.BoundedConductorFiniteness₂

theorem q_gt_one (x : LocalCorrespondence.LF) : 1 < x.q := by
  unfold LocalCorrespondence.LF.q
  have h1 : Ideal.absNorm x.v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  have h0 : Ideal.absNorm x.v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
  omega

theorem cpow_int_inj (x : LocalCorrespondence.LF) {A B : ℤ} (h : (x.q : ℂ) ^ (-((A : ℂ) * 1)) = (x.q : ℂ) ^ (-((B : ℂ) * 1))) : A = B := by
  have hq : (1 : ℝ) < x.q := by exact_mod_cast q_gt_one x
  simp only [mul_one] at h
  rw [show (-(A : ℂ)) = ((-A : ℤ) : ℂ) by push_cast; ring, show (-(B : ℂ)) = ((-B : ℤ) : ℂ) by push_cast; ring,
    Complex.cpow_intCast, Complex.cpow_intCast] at h
  have h' : ((x.q : ℝ) ^ (-A) : ℝ) = (x.q : ℝ) ^ (-B) := by
    apply Complex.ofReal_injective; push_cast; exact h
  have := zpow_right_injective₀ (by linarith : (0 : ℝ) < x.q) (ne_of_gt hq) h'
  omega

theorem isCond_unique {x : LocalCorrespondence.LF} {n : ℕ} {V : WD x n} {f f' : ℕ} (h : WeilDeligneDictionary.IsCond V f) (h' : WeilDeligneDictionary.IsCond V f') : f = f' := by
  obtain ⟨L, hL⟩ := h.1
  have := (h.2 L hL).symm.trans (h'.2 L hL)
  exact_mod_cast this

end ArtinGaloisProofs.BoundedConductorFiniteness₂
