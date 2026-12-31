import Mathlib
import ZilberPink.ModularCurves.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.TaylorAndDominanceEstimates

open Complex Metric Filter Topology

theorem hc_open : IsOpen ZilberPinkModularCurves.UpperHalfPlaneSet₅ := isOpen_lt continuous_const Complex.continuous_im

theorem hc_preconnected : IsPreconnected ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem zeros_countable_hc (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ZilberPinkModularCurves.UpperHalfPlaneSet₅) (p : ℂ)
    (hp : p ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) (hfp : f p ≠ 0) : {u | u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ ∧ f u = 0}.Countable := by
  have hA : AnalyticOnNhd ℂ f ZilberPinkModularCurves.UpperHalfPlaneSet₅ := hf.analyticOnNhd hc_open
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 := by
    rcases (hA x hx.1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc_preconnected hx.1 h hp)
        hfp
    · exact h
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz hzZ
  by_contra hne
  exact hz hne hzZ.2

end ZilberPinkModularCurves.A.TaylorAndDominanceEstimates
