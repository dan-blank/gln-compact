module
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Sizes
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.LocalPeriod.NumericalBounds
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.MeetProjection

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalPeriod
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : AbcNumberFields.LiftsT.Num s n C₀ p)
include h
theorem _root_.AbcNumberFields.LiftsT.dbl_lp {x x' : (NameSampleSpace → ZMod (p ^ n)) → W.M.F} {X Y : NameSampleSpace → ℤ} {Q : ℤ} {E' L₀ : NameSampleSpace → ZMod (p ^ n)} (hx : IsNormalPoint x)
    (hx' : IsNormalPoint x') (le : ShiftLe x (FZ W)) (uL₀ : Unif L₀)
    (nL₀ : pr (fun ω => L₀ ω ≠ rs _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (uE' : Unif E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (nE' : pr (fun ω => E' ω ≠ rs _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, Unif (pair E₁ E₂) ∧ pr (fun ω => E₁ ω ≠ rs _ X ω ∨ E₂ ω ≠ rs _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, Hat s E (fun ω => X ω + Q * Y ω) →
        dist (prZ (fun ω => X ω + Q * Y ω) (x (ln E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * kap s := by
  obtain ⟨s5, s4⟩ := h.share 4
  obtain ⟨s4', s3⟩ := h.share 3
  set V := fun ω => X ω + Q * Y ω with hV
  have fV : FunOf (rs (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, uL, iL, nL⟩ := exists_hat_indep hi.symm fV uL₀
  replace nL := nL.trans nL₀
  obtain ⟨u₁, i₁⟩ := shift_sub (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) uL (indep_left iL (funOf_fst _ _))
    (by fun_of)
  refine ⟨_, E', unif_pair u₁ uE' i₁, ?_, fun E hE => ?_⟩
  · refine (prob_le_add nL nE' fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, rs, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show ln (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [ln], box_comm,
    proj_box_eq_of_indep iL.symm (funOf_snd _ _) (hx'.inN _ uE') (hx'.eqv.fix uE') ((hx.eqv.fix uL).mono (funOf_fst _ _))]
  have d₁ := dist_self_proj_le_of_mostly_funOf h.two_le_J h.log_card_P hx.eqv (leUpToDist_zero_of_le le) uL hi.2.1 fV nL (by linarith)
  have d₂ := near h.two_le_J h.log_card_P hx.eqv (leUpToDist_zero_of_le le) uL hE.1
    ((prob_le_add nL hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (prZ V (x L)) (x E) (x L)]
end AbcFoundations.JetTheory.LocalPeriod
