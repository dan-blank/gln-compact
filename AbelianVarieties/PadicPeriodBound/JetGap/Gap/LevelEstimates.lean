import AbelianVarieties.PadicPeriodBound.JetGap.Gap.ModelSteps
import Mathlib.Probability.CDF
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Parts.Part03

open Filter Topology Matrix Fintype MeasureTheory
open scoped NNReal
noncomputable section
namespace PeriodBoundJetGap.Gap.Gd
open AbcFoundations HCone HeightLimitLattices FiniteLengthSystem ValLat JetTheory HeightLimitLattices.Nm

theorem lev {L L' : Type} [RkLat L] [RkLat L'] (x y : Fil L) (z : Fil L') (hm : mass L' = 1)
    (e : ∀ b, val (x.step b) = val (y.step b)) {α β h : ℝ} (A : ℝ≥0) (β0 : 0 ≤ β) (h0 : 0 ≤ h)
    (H : ∀ b, d1 (x.step b) (y.step b) ≤ α + β * (val (z.step b) - val (z.step (b + h)))) :
    dist (x.clip A) (y.clip A) ^ 2 ≤ 4 * A * (2 * A * α + β * h) := by
  have me : (x.clip A).mean = (y.clip A).mean := by
    rw [Fil.mean_eq_integral_step, Fil.mean_eq_integral_step]
    congr 1; ext a; simp only [Fil.step_clip_eq_ite]; split_ifs <;> simp [e]
  have k := (Fil.dist_sq_le_of_within (x.within_clip_self A) (y.within_clip_self A)).1
  rw [Fil.integral_abs_sub_of_mean_eq me] at k
  obtain ⟨i, l⟩ := Fil.integral_d1_le (z.addConst (-h)) z
  rw [hm, Real.sqrt_one, one_mul, Fil.dist_addConst_self hm, abs_neg, abs_of_nonneg h0] at l
  have i₂ : Integrable ((Set.Ioc (-(A : ℝ)) A).indicator fun _ => α) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have m := integral_mono_of_nonneg (f := fun a => rel ((x.clip A).step a) ((y.clip A).step a))
    (.of_forall fun _ => rel_nonneg _ _) (i₂.add (i.const_mul β)) (.of_forall fun a => by
      have d0 := mul_nonneg β0 (d1_nonneg ((z.addConst (-h)).step a) (z.step a))
      simp only [Fil.step_clip_eq_ite, Pi.add_apply]
      split_ifs with a₁ a₂
      · rw [rel_of_le le_rfl, Set.indicator_of_notMem (fun k => k.1.not_ge a₁)]; linarith
      · rw [Set.indicator_of_mem (show a ∈ Set.Ioc _ _ from ⟨not_le.1 a₁, a₂⟩), Fil.addConst_step, sub_neg_eq_add,
          d1_of_le (z.anti (le_add_of_nonneg_right h0))]
        exact (rel_le_d1 _ _).trans (H a)
      · rw [rel_of_le le_rfl, Set.indicator_of_notMem (fun k => a₂ k.2)]; linarith)
  rw [integral_add' i₂ (i.const_mul β), integral_const_mul, integral_indicator_const _ measurableSet_Ioc,
    Real.volume_real_Ioc_of_le (by linarith [A.coe_nonneg]), smul_eq_mul] at m
  have := mul_le_mul_of_nonneg_left l β0
  refine k.trans ?_
  rw [show (4 : ℝ) * A * (2 * A * α + β * h) = 2 * A * (2 * (2 * A * α + β * h)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)}
end PeriodBoundJetGap.Gap.Gd
