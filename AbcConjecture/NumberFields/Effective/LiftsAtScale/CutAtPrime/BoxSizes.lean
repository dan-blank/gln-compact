module
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.Stability
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Operations
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.BoxShifts

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalCut
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone LocalPeriod
theorem _root_.AbcNumberFields.LiftsT.ev_sizes_LocalCut (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (p : PrimeWindow₂ C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    Sizes s ((p.1 : ℕ) ^ n) (s.sz n C₀ k') (s.sz n C₀ k) := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_fit_of_uniform_atScale n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.ev_Del n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.ev_J_ge 18 (AbcNumberFields.LiftsT.T_num (by norm_num))] with
    s fit ⟨_, _, base⟩ hJ p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.base n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.base n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have le_sz : ∀ i, 1 ≤ i → s.base n C₀ ≤ s.sz n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.two_le_sz _ _ _, s.two_le_sz _ _ _, fun X hX => (fit _ X (le_sz k' (by omega)) hX).2 p,
    fun Y hY => (fit _ Y (le_sz k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.sz n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.sz, Sc.sz]
    push_cast
    have pow : (1 : ℝ) ≤ s.base n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.base n C₀ : ℝ) ^ k) * s.J ^ 5 := by gcongr; linarith
      _ = (s.base n C₀ : ℝ) ^ k * (18 * s.J ^ 5) := by ring
      _ ≤ (s.base n C₀ : ℝ) ^ k * s.base n C₀ := by gcongr
      _ ≤ (s.base n C₀ : ℝ) ^ k' := by rw [← pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end AbcFoundations.JetTheory.LocalCut
