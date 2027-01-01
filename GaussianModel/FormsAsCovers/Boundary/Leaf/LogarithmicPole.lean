import GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.UnitOrderRankOne
import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.PositiveThetaProfile

noncomputable section

namespace FormsAsCovers.Boundary.Leaf

open Real Set MeasureTheory Grand Grand.𝔸 FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch
open scoped SchwartzMap ComplexConjugate

variable {n : ℕ} {K : Complexify n 1} {b : BlurredBall n n} {x : Point 1} {F : 𝓢(Euc (Fin n), ℝ)} {μ : ℝ}

theorem hasSum_cell (h : Represents K b.toBallForms x) {f : ℂ → ℝ} (cont : Continuous f) (hF : ∀ v, F v = f (K.e v 0)) :
    HasSum (fun t : Atom 1 => exp (-π * ‖x.2.2 0 * t 0‖ ^ 2) * ∫ ζ : ℂ, exp (-π * ‖ζ‖ ^ 2) * f (x.1 0 0 * t 0 + ζ * x.2.1 0))
      (∫ y, Test.cell F 0 1 y ∂b.measure) := by
  classical
  have inj : Function.Injective fun (t : Atom 1) i => (K.f.symm t i : ℚ) := fun _ _ e => K.f.symm.injective (by simpa only [funext_iff, Int.cast_inj] using e)
  refine ((inj.hasSum_iff fun t no => ?_).2 (b.hasSum_integral (Test.cell F 0 1))).congr_fun fun t => ?_
  · refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => (Test.cell_apply _ _ one_ne_zero _).trans (ite_eq_right fun m => no ?_)))
    obtain ⟨a, rfl⟩ := b.fin_mem_lattice.1 (sub_zero (b.fin t) ▸ m)
    exact ⟨K.f a, by simp⟩
  simp only [Function.comp_apply, BallForms.m, Rat.cast_intCast, h.quad, K.comm]
  congr 1
  · simp [atomVec, dotProduct]
  refine (h.integral_blur (F := fun w => f (x.1 0 0 * t 0 + w 0)) (by fun_prop)).symm.trans
    (integral_congr_ae (.of_forall fun v => .symm ((Test.cell_apply _ _ one_ne_zero _).trans ((ite_eq_left ?_).trans ?_))))
  · rw [sub_zero]; exact b.fin_mem_lattice.2 ⟨K.f.symm t, by simp⟩
  rw [hF]; refine congrArg f ?_
  simp only [real_vec, BallForms.pos_apply, WithLp.ofLp_add, map_add, h.pos, K.comm]
  simp [Matrix.mulVec, dotProduct, atomVec]

end FormsAsCovers.Boundary.Leaf
