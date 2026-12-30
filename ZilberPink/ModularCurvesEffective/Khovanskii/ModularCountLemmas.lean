import Mathlib
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainLinear
import ZilberPink.ModularCurvesEffective.Khovanskii.ModularChains

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K.KhovanskiiModularChain

open Metric Set Module KhovanskiiArcs ChainPolynomialPullback ChainPolynomialAlgebra ChainPolynomialLift

theorem xT_sq_lt_one_and_inverse_and_hasDerivAt (t : ℝ) : realToOpenInterval t ^ 2 < 1 ∧ t = realToOpenInterval t * (1 - realToOpenInterval t * realToOpenInterval t)⁻¹ ∧
    HasDerivAt realToOpenInterval ((1 - realToOpenInterval t * realToOpenInterval t) * (1 - realToOpenInterval t * realToOpenInterval t) * (1 + realToOpenInterval t * realToOpenInterval t)⁻¹) t := by
  have h0 : 0 < 1 + 4 * t ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (8 * t) t :=
    (((hasDerivAt_pow 2 t).const_mul 4).const_add 1).congr_deriv (by simp; ring)
  have hder := ((hasDerivAt_id t).const_mul 2).div ((hd.sqrt h0.ne').const_add 1) (by positivity)
  unfold realToOpenInterval
  refine ⟨?_, ?_, hder.congr_deriv ?_⟩ <;> generalize Real.sqrt (1 + 4 * t ^ 2) = s at *
  all_goals
    have e1 : 2 * t / (1 + s) * (2 * t / (1 + s)) = (s - 1) / (s + 1) := by
      rw [add_comm 1 s]; field_simp; linear_combination (-1 : ℝ) * hss
  · rw [sq, e1, div_lt_one (by positivity)]; linarith
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring]; field_simp; ring
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring,
      show 1 + (s - 1) / (s + 1) = 2 * s / (s + 1) by field_simp; ring, add_comm 1 s]
    simp only [id]
    field_simp
    linear_combination (2 : ℝ) * hss

theorem yT_pos_and_inverse_and_hasDerivAt (u : ℝ) : 0 < yT u ∧ u = yT u + (-1) * (yT u)⁻¹ ∧
    HasDerivAt yT (yT u * yT u * (1 + yT u * yT u)⁻¹) u := by
  have h0 : 0 < u ^ 2 + 4 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * u) u :=
    ((hasDerivAt_pow 2 u).add_const 4).congr_deriv (by simp)
  have hder := ((hasDerivAt_id u).add (hd.sqrt h0.ne')).div_const 2
  unfold yT
  refine ⟨?_, ?_, hder.congr_deriv ?_⟩ <;> generalize Real.sqrt (u ^ 2 + 4) = s at *
  all_goals have hp : 0 < u + s := by nlinarith
  · positivity
  · field_simp; linear_combination (-1 : ℝ) * hss
  · rw [show 1 + (u + s) / 2 * ((u + s) / 2) = s * ((u + s) / 2) by linear_combination (-1 / 4 : ℝ) * hss]
    field_simp
    ring

theorem zT_re_eq_xT (t u : ℝ) : (zT t u).re = realToOpenInterval t := by simp [zT]
theorem zT_im_eq_add_yT (t u : ℝ) : (zT t u).im = 3 / 4 + yT u := by simp [zT]

theorem abs_re_zT_lt_one_and_lt_im (t u : ℝ) : |(zT t u).re| < 1 ∧ 3 / 4 < (zT t u).im := by
  rw [zT_re_eq_xT, zT_im_eq_add_yT]
  exact ⟨(sq_lt_one_iff_abs_lt_one _).1 (xT_sq_lt_one_and_inverse_and_hasDerivAt t).1, by linarith [(yT_pos_and_inverse_and_hasDerivAt u).1]⟩

theorem contDiff_zT (k : ℕ) : ContDiff ℝ k (fun p : ℝ × ℝ => zT p.1 p.2) := by
  have h1 : ContDiff ℝ k realToOpenInterval := by
    unfold realToOpenInterval
    exact ContDiff.div (by fun_prop) (contDiff_const.add (ContDiff.sqrt (by fun_prop)
      fun t => by positivity)) fun t => by positivity
  have h2 : ContDiff ℝ k yT := by
    unfold yT
    exact (contDiff_id.add (ContDiff.sqrt (by fun_prop) fun t => by positivity)).div_const 2
  unfold zT
  exact (Complex.ofRealCLM.contDiff.comp (h1.comp contDiff_fst)).add
    ((contDiff_const.add (Complex.ofRealCLM.contDiff.comp (h2.comp contDiff_snd))).mul contDiff_const)

noncomputable def HolomorphicGenerators : List (ℂ → ℂ) := [id, eP, eQ, eR, fun z => (dC z)⁻¹]
noncomputable def h1 (z : ℂ) : ℝ := (1 + z.re * z.re)⁻¹
noncomputable def h2 (z : ℂ) : ℝ := (1 + (z.im - 3 / 4) * (z.im - 3 / 4))⁻¹
noncomputable def RealGenerators : List (ℂ → ℝ) :=
  h1 :: h2 :: (HolomorphicGenerators.map (fun f z => (f z).re) ++ HolomorphicGenerators.map (fun f z => (f z).im))

theorem mem_GL {h : ℂ → ℝ} : h ∈ RealGenerators ↔ h = h1 ∨ h = h2 ∨ (∃ f ∈ HolomorphicGenerators, (fun z => (f z).re) = h) ∨
    ∃ f ∈ HolomorphicGenerators, (fun z => (f z).im) = h := by
  simp only [RealGenerators, List.mem_cons, List.mem_append, List.mem_map]

theorem mem_holomorphicGenerators {f : ℂ → ℂ} : f ∈ HolomorphicGenerators ↔ f = id ∨ f = eP ∨ f = eQ ∨ f = eR ∨ f = fun z => (dC z)⁻¹ := by
  simp only [HolomorphicGenerators, List.mem_cons, List.not_mem_nil, or_false]

theorem hc_open : IsOpen ZilberPinkModularCurves.UpperHalfPlaneSet₅ := isOpen_lt continuous_const Complex.continuous_im

theorem dinv (j0 : J0) {z : ℂ} (hz : z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) :
    HasDerivAt (fun z => (dC z)⁻¹) (-twoPiI₂ * (eP z * (dC z)⁻¹)) z := by
  obtain ⟨a1, a2, -, -, a3, -⟩ := j0.1 z hz
  refine (((a3.fun_pow 6).fun_inv (pow_ne_zero _ a1)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.mem_of_superset (hc_open.mem_nhds hz) fun w hw => ?_)
  · rw [← a2, rr]; push_cast; field_simp
  · show (dC w)⁻¹ = (sS w ^ 6)⁻¹
    rw [(j0.1 w hw).2.1]

theorem contDiffOn_of_mem_FL (j0 : J0) {f : ℂ → ℂ} (hf : f ∈ HolomorphicGenerators) (k : ℕ) : ContDiffOn ℝ k f ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
  have : DifferentiableOn ℂ f ZilberPinkModularCurves.UpperHalfPlaneSet₅ := fun z hz => by
    obtain ⟨-, -, -, -, -, -, -, -, a1, a2, a3⟩ := j0.1 z hz
    rcases mem_holomorphicGenerators.1 hf with rfl | rfl | rfl | rfl | rfl
    exacts [differentiableWithinAt_id, a1.differentiableAt.differentiableWithinAt,
      a2.differentiableAt.differentiableWithinAt, a3.differentiableAt.differentiableWithinAt,
      (dinv j0 hz).differentiableAt.differentiableWithinAt]
  exact (this.contDiffOn hc_open).restrict_scalars ℝ

theorem contDiffOn_of_mem_realGenerators (j0 : J0) {h : ℂ → ℝ} (hh : h ∈ RealGenerators) (k : ℕ) : ContDiffOn ℝ k h ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
  have c1 : ContDiff ℝ k (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have c2 : ContDiff ℝ k (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  rcases mem_GL.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact ((contDiff_const.add (c1.mul c1)).inv fun z => by
      have := mul_self_nonneg z.re; positivity).contDiffOn
  · exact ((contDiff_const.add ((c2.sub contDiff_const).mul (c2.sub contDiff_const))).inv fun z => by
      have := mul_self_nonneg (z.im - 3 / 4); positivity).contDiffOn
  · exact c1.comp_contDiffOn (contDiffOn_of_mem_FL j0 hf k)
  · exact c2.comp_contDiffOn (contDiffOn_of_mem_FL j0 hf k)

end ModularCurvesEffective.K.KhovanskiiModularChain
