module
public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Periodicity
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.MeetProjection
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.CombinedBounds
import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Depth
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Doubling.Step
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
set_option linter.unusedSectionVars false in
theorem _root_.AbcNumberFields.LiftsT.sizedLifts_zero (C₁ : ℝ) (a : ℕ) : AbcNumberFields.LiftsT.SizedLifts d n C₀ C₁ 0 a 0 := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.ev_t 0 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.zero hA).mono (by linarith) (by simp), Most.of_forall (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.G_zero E hE.1, Site.inc_zero]
  exact ((mean_reduction_and_norm_reduction p.1 0).2.trans nrm_zero).trans_le (pos a).le
end AbcFoundations.JetTheory
