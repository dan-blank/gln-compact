import ForMathlib.Complex.Holomorphic.Osgood
import ForMathlib.Complex.Plurisubharmonic.SubMeanValue
later_mathlib

open Filter Topology Set Metric MeasureTheory Real
open scoped ENNReal

namespace SeveralVariables

variable {f : ℂ → ℂ} {z : ℂ} {p r : ℝ}

theorem _root_.AnalyticOnNhd.log_norm_le_integral {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (closedBall 0 1)) (ne : H 0 ≠ 0) {g : UnitAddCircle → ℝ}
    (hg : Continuous g)
    (le : ∀ θ : UnitAddCircle, H θ.toCircle ≠ 0 → Real.log ‖H θ.toCircle‖ ≤ g θ) :
    Real.log ‖H 0‖ ≤ ∫ θ, g θ := by
  rw [← abs_one] at hH
  have jensen : Real.log ‖H 0‖ ≤ circleAverage (Real.log ‖H ·‖) 0 1 := by
    rw [hH.circleAverage_log_norm one_ne_zero ne, le_add_iff_nonneg_left]
    refine finsum_nonneg fun t ↦ ?_
    by_cases mem : t ∈ closedBall (0 : ℂ) |1|
    · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hH t) ?_
      simpa using log_nonpos (norm_nonneg t) (by simpa using mem)
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ mem]
  have isolated : ∀ᶠ t in codiscreteWithin (closedBall 0 |1|), H t ≠ 0 :=
    (hH.eqOn_zero_or_eventually_ne_zero_of_preconnected (convex_closedBall ..).isPreconnected)
      |>.resolve_left fun zero ↦ ne (zero (by simp))
  have almost : ∀ᵐ θ, H (circleMap 0 1 θ) ≠ 0 := by
    simpa using! ae_restrict_le_codiscreteWithin .univ (circleMap_preimage_codiscrete one_ne_zero
      (codiscreteWithin_mono sphere_subset_closedBall isolated))
  let c (θ : ℝ) : UnitAddCircle := (θ / (2 * π) : ℝ)
  have c_eq (θ) : (c θ).toCircle = circleMap 0 1 θ := by
    simp [c, AddCircle.toCircle_apply_mk, circleMap, mul_div_cancel₀]
  have below : (fun θ ↦ Real.log ‖H (circleMap 0 1 θ)‖) ≤ᵐ[volume] g ∘ c :=
    almost.mono fun θ off ↦ by simpa [c_eq] using le (c θ) (by rwa [c_eq])
  calc _ ≤ (2 * π)⁻¹ * ∫ θ in 0..2 * π, Real.log ‖H (circleMap 0 1 θ)‖ := jensen
    _ ≤ (2 * π)⁻¹ * ∫ θ in 0..2 * π, g (c θ) := by
        gcongr ?_ * ?_
        exact intervalIntegral.integral_mono_ae two_pi_pos.le
          (hH.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
          (Continuous.intervalIntegrable (by fun_prop) ..) below
    _ = ∫ θ, g θ := by
        simp [c, intervalIntegral.integral_comp_div (f := fun t : ℝ ↦ g t),
          ← UnitAddCircle.intervalIntegral_preimage 0, field]

theorem analyticOnNhd_comp_mul (hf : AnalyticOnNhd ℂ f (ball 0 r)) {v} (hv : v ∈ ball 0 r) :
    AnalyticOnNhd ℂ (fun t ↦ f (v * t)) (closedBall 0 1) :=
  hf.comp (fun _ _ ↦ by fun_prop) fun _ ↦ mul_mem_ball hv

theorem posLog_norm_le_integral_circle (hf : AnalyticOnNhd ℂ f (ball 0 r)) {v} (hv : v ∈ ball 0 r) :
    log⁺ ‖f 0‖ ≤ ∫ x : UnitAddCircle, log⁺ ‖f (v * x.toCircle)‖ := by
  have nonneg : 0 ≤ ∫ x : UnitAddCircle, log⁺ ‖f (v * x.toCircle)‖ :=
    integral_nonneg fun _ ↦ posLog_nonneg
  obtain zero | ne := eq_or_ne (f 0) 0
  · simpa [zero]
  have analytic := analyticOnNhd_comp_mul hf hv
  have continuous : Continuous fun x : UnitAddCircle ↦ f (v * x.toCircle) :=
    analytic.continuousOn.comp_continuous (by fun_prop) (by simp)
  refine max_le nonneg ?_
  simpa using analytic.log_norm_le_integral (by simpa) (continuous_posLog.comp continuous.norm)
    fun _ _ ↦ le_max_right ..

theorem ofReal_mul_measure_le {u : ℂ → ℝ} (continuous : ContinuousOn u (ball 0 r)) (nonneg : 0 ≤ u)
    (mean : ∀ v ∈ ball 0 r, u 0 ≤ ∫ x : UnitAddCircle, u (v * x.toCircle)) {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [SFinite μ]
    {S : Set X} (hS : MeasurableSet S) {φ : X → ℂ} (hφ : Continuous φ)
    (mapsTo : MapsTo φ S (ball 0 r)) {A : ℝ≥0∞}
    (invariant : ∀ c : Circle, ∫⁻ y in S, .ofReal (u (c * φ y)) ∂μ = A) :
    .ofReal (u 0) * μ S ≤ A := by
  have circle (v) (hv : v ∈ ball 0 r) :
      .ofReal (u 0) ≤ ∫⁻ x : UnitAddCircle, .ofReal (u (x.toCircle * v)) := by
    have hg : Continuous fun x : UnitAddCircle ↦ u (v * x.toCircle) :=
      continuous.comp_continuous (by fun_prop) fun x ↦ mul_mem_ball hv (by simp)
    grw [mean v hv, ofReal_integral_eq_lintegral_ofReal hg.integrable_circle
      (.of_forall fun _ ↦ nonneg _)]
    simp only [mul_comm, le_refl]
  have joint : ContinuousOn (fun w : X × UnitAddCircle ↦ u (w.2.toCircle * φ w.1)) (S ×ˢ univ) :=
    continuous.comp' (Continuous.continuousOn (by fun_prop)) fun w hw ↦ by simpa using mapsTo hw.1
  calc _ = ∫⁻ _ in S, .ofReal (u 0) ∂μ := (setLIntegral_const ..).symm
    _ ≤ ∫⁻ y in S, (∫⁻ x : UnitAddCircle, .ofReal (u (x.toCircle * φ y))) ∂μ :=
        setLIntegral_mono' hS fun y hy ↦ circle _ (mapsTo hy)
    _ = ∫⁻ x : UnitAddCircle, ∫⁻ y in S, .ofReal (u (x.toCircle * φ y)) ∂μ := by
        refine lintegral_lintegral_swap ?_
        rw [Measure.restrict_prod_eq_prod_univ]
        exact (joint.aemeasurable (hS.prod .univ)).ennreal_ofReal
    _ = A := by simp [invariant]

end SeveralVariables
