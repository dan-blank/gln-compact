import GaussianModel.MaassForms.Automorphic.LSeries.Fourier

noncomputable section
namespace Maass.Automorphic.Series
open Statement Filter Topology Set
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups
variable {f : ℍ → ℂ} {M : ℕ}

structure Invariant (M : ℕ) (f : ℍ → ℂ) : Prop where
  continuous : Continuous f
  eq (a b c d : ℤ) (z w : ℍ) : a * d - b * c = 1 → (M : ℤ) ∣ c → (M : ℤ) ∣ d - 1 → (w : ℂ) * (c * z + d) = a * z + b → f w = f z

namespace Invariant

theorem near (h : Invariant M f) {a b c d : ℤ} (e : a * d - b * c = 1) (u : (c : ZMod M) = 0) (v : (d : ZMod M) = 1) (n : c ≠ 0) {X : ℝ} (p : 0 < X)
    (t x : ℝ) : f (ofComplex (-(d / X : ℝ) / (c / X : ℝ) - 1 / ((c / X : ℝ) ^ 2 * ((t + x * X ^ 2 : ℝ) + I)))) =
      f (pt (t * (X ^ 2)⁻¹ + (a / c + x)) (X ^ 2)⁻¹) := by
  have k (r : ℝ) : r + I ≠ 0 := fun e => by simpa using congr($(e).im)
  refine h.eq d (-b) (-c) a _ _ (by linarith) ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simpa))
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simpa [u, v, sub_eq_zero] using congrArg (Int.cast (R := ZMod M)) e)) ?_
  rw [ofComplex_apply_of_im_pos, coe_pt (by positivity)]
  · have : (X : ℂ) ≠ 0 := by simpa using p.ne'
    have k := k (t + X ^ 2 * x)
    replace e : (a * d - b * c : ℂ) = 1 := mod_cast e
    have n : (c : ℂ) ≠ 0 := by simpa
    push_cast at k ⊢
    rw [show (b : ℂ) = (a * d - 1) / c by field_simp; linear_combination -e]
    field_simp; ring
  · have k := Complex.normSq_pos.2 (k (t + x * X ^ 2))
    have : (c / X : ℝ) ≠ 0 := by positivity
    generalize (c / X : ℝ) = r, (d / X : ℝ) = s, t + x * X ^ 2 = w at *
    rw [← Complex.ofReal_pow]; simp [-Complex.ofReal_pow, neg_div]; positivity

end Invariant
end Maass.Automorphic.Series
