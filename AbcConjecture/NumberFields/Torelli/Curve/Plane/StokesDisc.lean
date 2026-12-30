import AbcConjecture.NumberFields.Torelli.Curve.Plane.StokesAnnulus

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem Plane_rad_tendsto {b : ℝ} (hb : 0 < b) : Tendsto (fun n : ℕ => b / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => mem_Ioi.2 (by positivity)⟩
  have : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  simpa using this.const_div_atTop b |>.congr fun n => rfl

theorem Plane_rad_lt {b : ℝ} (hb : 0 < b) (n : ℕ) : b / ((n : ℝ) + 2) < b := by
  rw [div_lt_iff₀ (by positivity)]; nlinarith [n.cast_nonneg (α := ℝ)]

theorem Plane_tendsto_small_ball {g : ℂ → ℂ} {b : ℝ} (hb : 0 < b) (hi : IntegrableOn g (closedBall c b)) :
    Tendsto (fun n : ℕ => ∫ u in closedBall c (b / ((n : ℝ) + 2)), g u) atTop (𝓝 0) := by
  have hanti : Antitone fun n : ℕ => closedBall c (b / ((n : ℝ) + 2)) := fun m n hmn =>
    closedBall_subset_closedBall (div_le_div_of_nonneg_left hb.le (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 2)))
  have := tendsto_setIntegral_of_antitone (μ := volume) (f := g) (fun n => measurableSet_closedBall) hanti
    ⟨0, hi.mono_set (closedBall_subset_closedBall (by
      have := Plane_rad_lt hb 0; linarith))⟩
  have hnull : volume (⋂ n : ℕ, closedBall c (b / ((n : ℝ) + 2))) = 0 := by
    refine measure_mono_null (fun u hu => ?_) (measure_singleton c)
    rw [mem_iInter] at hu
    have hd : ∀ n : ℕ, dist u c ≤ b / ((n : ℝ) + 2) := fun n => mem_closedBall.1 (hu n)
    have h0 : dist u c ≤ 0 := ge_of_tendsto' ((Plane_rad_tendsto hb).mono_right nhdsWithin_le_nhds) hd
    exact mem_singleton_iff.2 (dist_le_zero.1 h0)
  rwa [setIntegral_measure_zero _ hnull] at this

end AbcNumberFields.Torelli
