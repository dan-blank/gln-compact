import Mathlib
import ZilberPink.Modular.Reduction.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.UltrafilterGermLemmas

open Filter Polynomial Set Topology

noncomputable section

theorem mem_analyticOnUnitIntervalAlgebra {f : OpenUnitInterval → ℂ} :
    f ∈ AnalyticOnUnitIntervalAlgebra ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Ioo 0 1) ∧ ∀ t : OpenUnitInterval, f t = F t := Iff.rfl

def half : OpenUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem An_ne_zero_iff_exists_apply_ne_zero (f : AnalyticOnUnitIntervalAlgebra) : f ≠ 0 ↔ ∃ t : OpenUnitInterval, (f : OpenUnitInterval → ℂ) t ≠ 0 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (Subtype.ext (funext h'))
  · rintro ⟨t, ht⟩ rfl
    exact ht rfl

theorem iso_zero {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1)) (h : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ∀ᶠ z in 𝓝[≠] p, F z ≠ 0 := by
  rcases (hF p hp).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exfalso
    obtain ⟨t, ht, hFt⟩ := h
    exact hFt (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hp h0 ht)
  · exact h0

theorem exists_ne_of_ne {f : AnalyticOnUnitIntervalAlgebra} (hf : f ≠ 0) {F : ℝ → ℂ} (hfF : ∀ t : OpenUnitInterval, (f : OpenUnitInterval → ℂ) t = F t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
  obtain ⟨t, ht⟩ := (An_ne_zero_iff_exists_apply_ne_zero f).1 hf
  exact ⟨t, t.2, by rwa [← hfF]⟩

theorem R3a_holds : ZilberPinkModular.Z.R3a := by
  letI : Nontrivial AnalyticOnUnitIntervalAlgebra := ⟨⟨0, 1, fun h => by
      have := congrArg (fun f : AnalyticOnUnitIntervalAlgebra => (f : OpenUnitInterval → ℂ) half) h
      simp at this⟩⟩
  letI : NoZeroDivisors AnalyticOnUnitIntervalAlgebra := ⟨fun {f g} hfg => by
      by_contra hne
      push Not at hne
      obtain ⟨F, hF, hfF⟩ := mem_analyticOnUnitIntervalAlgebra.1 f.2
      obtain ⟨G, hG, hgG⟩ := mem_analyticOnUnitIntervalAlgebra.1 g.2
      have e1 := iso_zero hF (exists_ne_of_ne hne.1 hfF) half.2
      have e2 := iso_zero hG (exists_ne_of_ne hne.2 hgG) half.2
      have e3 : ∀ᶠ z in 𝓝[≠] (half : ℝ), z ∈ Ioo (0 : ℝ) 1 :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds half.2)
      obtain ⟨z, hz1, hz2, hz3⟩ := (e1.and (e2.and e3)).exists
      have := congrArg (fun h : AnalyticOnUnitIntervalAlgebra => (h : OpenUnitInterval → ℂ) ⟨z, hz3⟩) hfg
      simp only [Subalgebra.coe_mul, Pi.mul_apply, hfF, hgG, ZeroMemClass.coe_zero, Pi.zero_apply,
        mul_eq_zero] at this
      rcases this with h | h
      exacts [hz1 h, hz2 h]⟩
  exact NoZeroDivisors.to_isDomain _

end

end ZilberPinkModular.Z.UltrafilterGermLemmas
