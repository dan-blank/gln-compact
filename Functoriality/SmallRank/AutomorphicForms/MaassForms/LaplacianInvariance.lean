import Functoriality.SmallRank.AutomorphicForms.MaassForms.LaplacianCalculus
open UpperHalfPlane Filter Topology Matrix
open scoped MatrixGroups ContDiff
noncomputable section
namespace MaassForm
theorem line_deriv (z u : ℂ) : HasDerivAt (fun t : ℝ => z + t * u) u 0 := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u).const_add z
theorem IsSmoothOnUpperHalfPlane.hd {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (u : ℂ) (z : ℍ) :
    HasDerivAt (fun t : ℝ => f (ofComplex (z + t * u))) (MaassForm.dd u f z) 0 := by
  have d := ((h.at z.im_pos).differentiableAt (by simp)).hasFDerivAt
  exact (d.comp_hasDerivAt_of_eq 0 (line_deriv z u) (by simp)).differentiableAt.hasDerivAt
variable {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det)
def mo (g : GL (Fin 2) ℝ) (w : ℂ) : ℂ := num g w / denom g w
include hg
theorem moebius_eq_smul_ofComplex {w : ℂ} (hw : 0 < w.im) : mo g w = (g • ofComplex w : ℍ) := by
  rw [coe_smul_of_det_pos (by simpa using hg), coe_ofComplex_of_im_pos hw, mo]
theorem IsSmoothOnUpperHalfPlane.smul {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) : IsSmoothOnUpperHalfPlane fun z => f (g • z) := by
  have c : ContDiffOn ℝ ∞ (mo g) {z | 0 < z.im} := by
    have a : ContDiffOn ℝ ∞ (num g) {z | 0 < z.im} := by unfold num; fun_prop
    have b : ContDiffOn ℝ ∞ (denom g) {z | 0 < z.im} := by unfold denom; fun_prop
    exact (a.mul (b.inv fun w hw => denom_ne_zero_of_im g (ne_of_gt hw))).congr
      fun w _ => div_eq_mul_inv _ _
  refine (h.comp c fun w hw => ?_).congr fun w hw => ?_
  · show 0 < (mo g w).im
    rw [moebius_eq_smul_ofComplex hg hw]; exact (g • ofComplex w).im_pos
  · simp only [Function.comp_apply, moebius_eq_smul_ofComplex hg hw, ofComplex_apply]
end MaassForm
