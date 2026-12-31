import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology

namespace ZilberPinkModularCurves.P.AnalyticGerms

open ZilberPinkModularCurves.P

instance nontrivialO : Nontrivial O := ⟨⟨tG, 0, localParameter_ne_zero⟩⟩

instance noZeroDivisorsO : NoZeroDivisors O := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨_, g, hg, rfl⟩ := a
  obtain ⟨_, k, hk, rfl⟩ := b
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · exact Or.inl (Subtype.ext (Germ.coe_eq.mpr h1))
  rcases hk.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
  · exact Or.inr (Subtype.ext (Germ.coe_eq.mpr h2))
  exfalso
  have h3 : ((g * k : ℂ → ℂ) : G0) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : G0) := congrArg Subtype.val hab
  have h4 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z * k z = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h3)
  obtain ⟨z, hz1, hz2, hz3⟩ := (h1.and (h2.and h4)).exists
  exact mul_ne_zero hz1 hz2 hz3

end ZilberPinkModularCurves.P.AnalyticGerms
