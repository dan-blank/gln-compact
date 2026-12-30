import AbcConjecture.NumberFields.Torelli.Curve.Plane.DerivativeIntegrals

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem Plane_circleMap_polar (t θ : ℝ) : c + Complex.polarCoord.symm (t, θ) = circleMap c t θ := by
  simp [circleMap, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem Plane_norm_circleMap {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : ‖circleMap c t θ - c‖ = t := by
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg ht]

theorem Plane_continuous_circleMap2 : Continuous fun p : ℝ × ℝ => circleMap c p.1 p.2 := by
  simp only [circleMap]; fun_prop

theorem Plane_polar_ann {a b : ℝ} (ha : 0 < a) (F : ℂ → ℂ)
    (hF0 : ∀ u, u ∉ closedBall c b \ ball c a → F u = 0) (hFc : ContinuousOn F (closedBall c b \ ball c a)) :
    ∫ u, F u = ∫ t in a..b, ∫ θ in (-π)..π, (t : ℂ) * F (circleMap c t θ) := by
  rcases le_or_gt a b with hab | hab
  swap
  · have : ∀ u, F u = 0 := fun u => hF0 u fun hu => by
      have h1 := mem_closedBall.1 hu.1; have h2 : ¬ dist u c < a := hu.2; linarith
    simp only [this, mul_zero, intervalIntegral.integral_zero, integral_zero]
  rw [← integral_add_left_eq_self F c, ← Complex.integral_comp_polarCoord_symm (fun u => F (c + u))]
  set K : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * F (circleMap c p.1 p.2) with hK
  have hKe : ∀ p : ℝ × ℝ, p.1 • F (c + Complex.polarCoord.symm p) = K p := fun p => by
    rw [show p = (p.1, p.2) from rfl, Plane_circleMap_polar, Complex.real_smul]
  simp only [hKe]
  have hS : Icc a b ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
    change _ ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-π) π
    exact prod_mono (fun t ht => lt_of_lt_of_le ha ht.1) subset_rfl
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (polarCoord.open_target.measurableSet) hS]
  swap
  · rintro ⟨t, θ⟩ ⟨hp, hn⟩
    change _ ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π at hp
    have ht : 0 < t := hp.1
    have hnt : t ∉ Icc a b := fun h' => hn ⟨h', hp.2⟩
    simp only [hK]
    rw [hF0 _ fun hu => hnt ?_, mul_zero]
    have h1 := mem_closedBall.1 hu.1
    have h2 : ¬ dist (circleMap c t θ) c < a := hu.2
    rw [dist_eq_norm, Plane_norm_circleMap ht.le] at h1 h2
    exact ⟨by linarith, h1⟩
  have hKc : ContinuousOn K (Icc a b ×ˢ Icc (-π) π) := by
    refine (continuous_ofReal.comp continuous_fst).continuousOn.mul (hFc.comp Plane_continuous_circleMap2.continuousOn ?_)
    rintro ⟨t, θ⟩ ⟨ht, -⟩
    have ht0 : 0 ≤ t := ha.le.trans ht.1
    refine ⟨mem_closedBall.2 ?_, fun h' => ?_⟩
    · rw [dist_eq_norm, Plane_norm_circleMap ht0]; exact ht.2
    · have h2 := mem_ball.1 h'; rw [dist_eq_norm, Plane_norm_circleMap ht0] at h2; linarith [ht.1]
  have hKi : IntegrableOn K (Icc a b ×ˢ Ioo (-π) π) :=
    (hKc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono subset_rfl Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod] at hKi ⊢
  rw [setIntegral_prod K hKi, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_Ioc_eq_integral_Ioo]

end AbcNumberFields.Torelli
