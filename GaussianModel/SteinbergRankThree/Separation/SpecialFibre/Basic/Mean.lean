import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.RealFiniteParts

noncomputable section
namespace SteinbergRankThree.Separation
open Filter Topology MeasureTheory Metric

variable [Datum] {R r c ε : ℝ} {f g : Addr → ℝ}

instance : (volume : Measure RealAddress).IsAddHaarMeasure :=
  have : (volume : Measure (Fin 3 → Fin 3 → ℝ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  Measure.pi.isAddHaarMeasure _

instance : BorelSpace RealAddress :=
  have : BorelSpace (Fin 3 → Fin 3 → ℝ) := Pi.borelSpace
  Pi.borelSpace

instance : SigmaFinite (volume : Measure RealAddress) := Measure.IsAddHaarMeasure.sigmaFinite _

def ballProb : Measure RealAddress := (volume (closedBall (0 : RealAddress) 1))⁻¹ • volume.restrict (closedBall 0 1)

instance : IsProbabilityMeasure ballProb :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne

theorem mean_eq_integral (R f) : mean R f = ∫ v, f (re (R • v)) ∂ballProb := setAverage_eq' ..
@[simp] theorem mean_const (R c) : mean R (fun _ => c) = c := by simp [mean_eq_integral]
@[simp] theorem mean_zero (f) : mean 0 f = f 0 := by simp [mean_eq_integral]
@[fun_prop] theorem continuous_mean {X : Type*} [TopologicalSpace X] {R : X → ℝ} {f : X → Addr → ℝ} (a : Continuous R) (b : Continuous fun x : X × Addr => f x.1 x.2) :
    Continuous fun x => mean (R x) (f x) := by
  simp only [mean, setAverage_eq]
  refine Continuous.const_smul (continuous_iff_continuousAt.2 fun x => ?_) (volume.real (closedBall (0 : RealAddress) 1))⁻¹
  have c : Continuous fun p : X × RealAddress => f p.1 (re (R p.1 • p.2)) := b.comp (f := fun p : X × RealAddress => (p.1, re (R p.1 • p.2))) (by fun_prop)
  have i y : IntegrableOn (fun v => f y (re (R y • v))) (closedBall 0 1) := (c.comp (.prodMk_right y)).continuousOn.integrableOn_compact (isCompact_closedBall ..)
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (volume.real (closedBall (0 : RealAddress) 1))
  obtain ⟨U, m, u⟩ := (isCompact_closedBall (0 : RealAddress) 1).mem_uniformity_of_prod (f := fun y v => f y (re (R y • v))) c.continuousOn (Set.mem_univ x) (dist_mem_uniformity d)
  filter_upwards [nhdsWithin_univ x ▸ m] with y h
  rw [dist_eq_norm, ← integral_sub (i y) (i x)]
  exact (norm_setIntegral_le_of_norm_le_const (C := δ) measure_closedBall_lt_top fun v k => le_of_lt (u y h v k)).trans_lt (by rwa [mul_comm])

end SteinbergRankThree.Separation
