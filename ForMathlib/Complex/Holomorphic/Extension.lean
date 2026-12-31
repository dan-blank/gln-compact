import ForMathlib.Complex.Holomorphic.Osgood

open Complex Filter Metric Set Topology

theorem AnalyticOnNhd.exists_eventuallyEq_mul_of_analyticOrderAt_le {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U)
    (hg : AnalyticOnNhd ℂ g U) (le : ∀ w ∈ U, analyticOrderAt g w ≤ analyticOrderAt f w) :
    ∃ h, AnalyticOnNhd ℂ h U ∧ ∀ w ∈ U, f =ᶠ[𝓝 w] g * h := by
  have quotient : MeromorphicOn (f / g) U := hf.meromorphicOn.div hg.meromorphicOn
  have order (w) (hw : w ∈ U) : 0 ≤ meromorphicOrderAt f w - meromorphicOrderAt g w := by
    have le : meromorphicOrderAt g w ≤ meromorphicOrderAt f w := by
      rw [(hf w hw).meromorphicOrderAt_eq, (hg w hw).meromorphicOrderAt_eq]
      exact ENat.monotone_map_iff.2 Nat.mono_cast (le w hw)
    grw [sub_eq_add_neg, ← le]
    simp [← sub_eq_add_neg]
  let h := toMeromorphicNFOn (f / g) U
  have hh : AnalyticOnNhd ℂ h U := fun w hw ↦ by
    rw [← (meromorphicNFOn_toMeromorphicNFOn _ U hw).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn quotient hw,
      meromorphicOrderAt_div (hf w hw).meromorphicAt (hg w hw).meromorphicAt]
    exact order w hw
  refine ⟨h, hh, fun w hw ↦ ?_⟩
  obtain g_zero | ne := (hg w hw).eventually_eq_zero_or_eventually_ne_zero
  · have f_zero : ∀ᶠ z in 𝓝 w, f z = 0 :=
      analyticOrderAt_eq_top.1 (eq_top_mono (le w hw) (analyticOrderAt_eq_top.2 g_zero))
    filter_upwards [f_zero, g_zero] using by simp +contextual
  have punctured : f =ᶠ[𝓝[≠] w] g * h := by
    filter_upwards
      [ne, quotient.toMeromorphicNFOn_eq_self_on_nhdsNE hw] with z ne (eq : h z = f z / g z)
    rw [Pi.mul_apply, eq, mul_div_cancel₀ _ ne]
  exact ((hf w hw).frequently_eq_iff_eventually_eq ((hg w hw).mul (hh w hw))).1 punctured.frequently
