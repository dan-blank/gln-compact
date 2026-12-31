import ForMathlib.Complex.Plurisubharmonic.Basic
later_mathlib

open Filter Topology Set Metric MeasureTheory Real InnerProductSpace

instance instIsProbabilityMeasureUnitAddCircleVolume_forMathlib : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

@[fun_prop]
theorem Continuous.integrable_circle {f : UnitAddCircle → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem Metric.mul_mem_ball {t z : ℂ} {ρ : ℝ} (ht : t ∈ ball 0 ρ) (hz : z ∈ closedBall 0 1) :
    t * z ∈ ball 0 ρ := by
  rw [mem_ball_zero_iff] at ht ⊢
  grw [norm_mul, mem_closedBall_zero_iff.1 hz, mul_one, ht]
