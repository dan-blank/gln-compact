import Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
import Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Functoriality.SmallRank.LFunctions.LocalFactors.LaurentEntire
open MeasureTheory Filter Topology Complex
open scoped FourierTransform
noncomputable section
namespace SymplecticTransfer.HeightCountXiIntegral
theorem tprod_continuous_ne_zero_norm_le {ι : Type} {u : ι → ℝ} (hu : Summable u) {l : ι → ℝ → ℂ} (hc : ∀ i, Continuous (l i))
    (h : ∀ i τ, ‖l i τ - 1‖ ≤ u i) (h0 : ∀ i τ, l i τ ≠ 0) : Continuous (fun τ => ∏' i, l i τ) ∧
    (∀ τ, ∏' i, l i τ ≠ 0) ∧ ∀ τ, ‖∏' i, l i τ‖ ≤ Real.exp (∑' i, u i) := by
  have e : ∀ i τ, l i τ = 1 + (l i τ - 1) := fun _ _ => by ring
  have s : ∀ τ, Summable fun i => ‖l i τ - 1‖ := fun τ =>
    hu.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => h i τ
  refine ⟨?_, fun τ => ?_, fun τ => ?_⟩
  · have := hu.hasProdLocallyUniformlyOn_one_add (f := fun i τ => l i τ - 1) isOpen_univ
      (Eventually.of_forall fun i τ _ => h i τ) fun i => ((hc i).sub continuous_const).continuousOn
    simp only [← e] at this
    rw [← continuousOn_univ]
    exact TendstoLocallyUniformlyOn.continuousOn this (Frequently.of_forall fun t =>
      (continuous_finsetProd t fun i _ => hc i).continuousOn)
  · have := tprod_one_add_ne_zero_of_summable (f := fun i => l i τ - 1) (fun i => by
      rw [← e]; exact h0 i τ) (s τ)
    simpa only [← e] using this
  · have m := (multipliable_one_add_of_summable (s τ)).hasProd
    have := le_of_tendsto' (Tendsto.norm m) (b := Real.exp (∑' i, u i)) fun t => by
      have a := t.norm_prod_one_add_sub_one_le fun i => l i τ - 1
      have b := norm_le_norm_sub_add (∏ i ∈ t, (1 + (l i τ - 1))) 1
      have c : ∑ i ∈ t, ‖l i τ - 1‖ ≤ ∑' i, u i := (Finset.sum_le_sum fun i _ => h i τ).trans
        (hu.sum_le_tsum t fun i _ => (norm_nonneg _).trans (h i τ))
      have := Real.exp_le_exp.2 c
      rw [norm_one] at b
      linarith
    simpa only [← e] using this
theorem line_ne {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f ≠ 0) (ς : ℝ) :
    ∀ᶠ τ : ℝ in 𝓝[≠] 0, f (ς + τ * I) ≠ 0 := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  rcases (hf.analyticAt ς).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (funext fun z => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ _) h (Set.mem_univ z)) h0
  · refine Tendsto.eventually (f := fun τ : ℝ => (ς + τ * I : ℂ)) (p := fun z => f z ≠ 0) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) h
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      simpa using hτ
theorem mellin_ne {g : ℝ → ℂ} (hc : Continuous g) (hi : Integrable g) (h0 : g ≠ 0) (ς : ℝ) :
    ∃ u : ℝ, 0 < u ∧ ∫ τ : ℝ, g τ * (u : ℂ) ^ (ς + τ * I : ℂ) ≠ 0 := by
  by_contra hh
  push Not at hh
  have z : 𝓕 g = 0 := by
    funext w
    have := hh (Real.exp (-2 * Real.pi * w)) (Real.exp_pos _)
    have e : ∀ τ : ℝ, g τ * (Real.exp (-2 * Real.pi * w) : ℂ) ^ (ς + τ * I : ℂ) =
        cexp (↑(-2 * Real.pi * w) * ς) * (cexp (↑(-2 * Real.pi * τ * w) * I) • g τ) := fun τ => by
      rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'), ← ofReal_log (Real.exp_pos _).le,
        Real.log_exp, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, mul_comm]
      congr 2; push_cast; ring
    simp only [e, integral_const_mul] at this
    rw [Real.fourier_real_eq_integral_exp_smul]
    exact (mul_eq_zero.1 this).resolve_left (exp_ne_zero _)
  have := hc.fourierInv_fourier_eq hi (by rw [z]; exact integrable_zero _ _ _)
  rw [z] at this
  apply h0
  rw [← this]; funext w; simp [Real.fourierInv_eq]
end SymplecticTransfer.HeightCountXiIntegral
