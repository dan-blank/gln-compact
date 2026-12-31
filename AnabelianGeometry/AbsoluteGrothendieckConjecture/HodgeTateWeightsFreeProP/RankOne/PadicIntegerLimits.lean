import Mathlib

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

section

variable {p : ℕ} [Fact p.Prime]

theorem cont_of_mod {X : Type*} [TopologicalSpace X] (f : X → ℤ_[p])
    (hf : ∀ r : ℕ, IsLocallyConstant fun x => PadicInt.toZModPow r (f x)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε hp1
  filter_upwards [(hf r).eventually_eq x] with y hy
  have hmem : f y - f x ∈ Ideal.span {(p : ℤ_[p]) ^ r} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hy, sub_self]
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at hmem
  rw [dist_eq_norm]
  refine lt_of_le_of_lt hmem ?_
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hr

variable {μ : Type*} [Monoid μ]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
