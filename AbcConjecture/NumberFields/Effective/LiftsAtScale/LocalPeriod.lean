module
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Periodicity
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.MeetProjection
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.CombinedBounds
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.LocalPeriod.MeetProjection
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone LocalPeriod
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.AbcNumberFields.LiftsT.dbl_loc (c : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] (hbe0 : 4 * c + 5 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (p : PrimeWindow₂ C₀ s.J) (W : ResData p.1) [W.IsDense]
    (x x' : (NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : NameSampleSpace → ℤ) (Q : ℤ) (E' : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)),
    IsNormalPoint x → IsNormalPoint x' → ShiftLe x (FZ W) → ShiftLe x' (FZ W) → Loc X → Loc Y → Fit s n C₀ (fun ω => X ω + Q * Y ω) →
    Unif E' → Indep E' (fun ω => X ω + Q * Y ω) → pr (fun ω => E' ω ≠ rs _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, Unif (pair E₁ E₂) ∧ pr (fun ω => E₁ ω ≠ rs _ X ω ∨ E₂ ω ≠ rs _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, Hat s E (fun ω => X ω + Q * Y ω) →
        dist (prZ (fun ω => X ω + Q * Y ω) (x (ln E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.ti c := by
  filter_upwards [AbcNumberFields.LiftsT.ev_num n h₀,
    AbcNumberFields.LiftsT.ev_kap (c + 1) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_ti_le_atScale 8 0 c (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ fit uE' hi nE'
  clear hbe0
  obtain ⟨L₀, uL₀, nL₀⟩ := fit.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := AbcNumberFields.LiftsT.dbl_lp (num p) hx hx' le uL₀ nL₀ uE' hi nE'
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (kap_nonneg s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end AbcFoundations.JetTheory
