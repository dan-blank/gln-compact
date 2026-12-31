module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Locality
public import AbcConjecture.Foundations.WittJets.Definitions.LimitStructures
public import AbcConjecture.Foundations.Heights.ShearWords.InvariantShears
import AbcConjecture.Foundations.Heights.AlmostIsometry.Variables
import AbcConjecture.Foundations.Heights.PairSizes.Shear

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.WittJets.BlockFrames
open Heights Heights.Regime

variable {R : Regime}

theorem tendsto_logScaleSq : Tendsto (fun i => R.LogScaleSq i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_J

theorem tendsto_mul_J (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_J.eventually_gt_atTop 0] with i hJ
  rw [mul_div_cancel_right₀ _ hJ.ne']

theorem isSize_logScaleSq : R.IsSize R.LogScaleSq ∧ R.sz R.LogScaleSq = 0 :=
  isSize_of_tendsto (Eventually.of_forall fun _ => le_rfl) two_pos tendsto_logScaleSq

theorem isSize_mul_J {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.IsSize (fun i => t * R.J i) ∧ R.sz (fun i => t * R.J i) = t := by
  refine isSize_of_tendsto ?_ h2 (tendsto_mul_J t)
  filter_upwards [tendsto_logScaleSq.eventually_le_const h0, tendsto_J.eventually_gt_atTop 0] with i hi hJ
  rwa [div_le_iff₀ hJ] at hi

theorem tendsto_posLog_div {u : IntegerSeq} (h : R.Exp u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.sz fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (Exp.tendsto_log ⟨C, hC.mono fun i hi => by simpa using hi⟩).1

theorem tendsto_posLog_const_div (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_J

theorem mul_exp_logScaleSq_le {u : IntegerSeq} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.LogScaleSq i) ≤ Real.exp (t * R.J i) := by
  have lim := (PairSizes.tendsto_log_J.add h).add tendsto_logScaleSq
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, tendsto_J.eventually_gt_atTop 0] with i hi hJ
  rw [← add_div, ← add_div, div_le_iff₀ hJ] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hJ, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _

theorem small_smul {X : IntVariableSeq} (h : R.HasSize X R.LogScaleSq) (c : ℤ) : R.Small ((c : IntegerSeq) • X) := fun ε hε => by
  refine ShearWords.below_smul h.below _ ?_
  filter_upwards [mul_exp_logScaleSq_le (u := c) (tendsto_posLog_const_div c) hε, tendsto_J.eventually_ge_atTop 1] with i hi hJ
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hJ

theorem negl_pair_smul_prod_of_config {σ : Type} [Fintype σ] {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) {α γ : σ} (hne : γ ≠ α)
    (u : IntegerSeq) : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((UniformNameMeasure.map (Z α i)).prod (UniformNameMeasure.map ((u • Z γ) i))) :=
  AlmostIsometry.negligible_pair_of_family (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.nInd α (fun _ : Unit => γ) fun _ => hne).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()

end AbcFoundations.WittJets.BlockFrames
