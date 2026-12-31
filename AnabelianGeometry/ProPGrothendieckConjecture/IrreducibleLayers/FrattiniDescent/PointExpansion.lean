import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.SkolemNoether
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.PowerSeriesEvaluation

noncomputable section
namespace ProPGrothendieck.IR
open Matrix
open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
theorem eval_factors_through_expansion_at_point {p : ℕ} [Fact p.Prime] {I : Type} [Finite I] (a : I → ℂ_[p]) (ha : ∀ i, ‖a i - 1‖ < 1) : ∃ F : MvPowerSeries I ℂ_[p] → ℂ_[p], ∀ (c : I → ℂ_[p]) (ev : MvPowerSeries I ℤ_[p] →+* _)
    (e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]), (∀ i, ‖c i - 1‖ < 1) → Continuous ev → Continuous e → (∀ i, ev (1 + X i) = C (c i) * (1 + X i)) → (∀ i, e (1 + X i) = c i * a i) → ∀ f, e f = F (ev f) := by
  let S : Subring ℂ_[p] :=
    { carrier := Metric.closedBall 0 1
      mul_mem' := fun u v => mem_closedBall_zero_iff.2 ((norm_mul_le _ _).trans (mul_le_one₀ (mem_closedBall_zero_iff.1 u) (norm_nonneg _) (mem_closedBall_zero_iff.1 v)))
      one_mem' := by simp
      add_mem' := fun u v => mem_closedBall_zero_iff.2 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_closedBall_zero_iff.1 u) (mem_closedBall_zero_iff.1 v)))
      zero_mem' := by simp
      neg_mem' := fun u => by simpa using u }
  have : CompleteSpace S := (Metric.isClosed_closedBall (x := (0 : ℂ_[p])) (ε := 1)).completeSpace_coe
  have := isLinearTopology_of_norm_le_one (S := S) fun x => mem_closedBall_zero_iff.1 x.2
  have he : HasEval fun i => (⟨a i - 1, mem_closedBall_zero_iff.2 (ha i).le⟩ : S) := ⟨fun i => tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ha i), by simp [Filter.cofinite_eq_bot]⟩
  have ci : Continuous (RingHom.id S) := continuous_id
  have inj : Function.Injective (map (σ := I) S.subtype) := fun f g h => ext fun d => Subtype.ext (congrArg (coeff d) h)
  refine ⟨fun g => (eval₂Hom ci he (Function.invFun (map S.subtype) g)).1, fun c ev e hc c1 c2 e1 e2 f => ?_⟩
  let ι : ℤ_[p] →+* S := (zC p).codRestrict S fun z => mem_closedBall_zero_iff.2 ((norm_algebraMap' ℂ_[p] z.1).trans_le z.2)
  have cι : Continuous ((C (σ := I)).comp ι) := WithPiTopology.continuous_C.comp (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).subtype_mk _)
  let d i : S := ⟨c i - 1, mem_closedBall_zero_iff.2 (hc i).le⟩
  have hb : HasEval fun i => (C (d i) * (1 + X i) + X i : MvPowerSeries I S) := ⟨fun i => LinearTopology.isTopologicallyNilpotent_of_constantCoeff (by
    simpa [IsTopologicallyNilpotent] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := d i) (hc i)), by simp [Filter.cofinite_eq_bot]⟩
  have cE : Continuous (eval₂Hom cι hb) := coe_eval₂Hom cι hb ▸ continuous_eval₂ cι hb
  have xE : ∀ i, eval₂Hom cι hb (X i) = C (d i) * (1 + X i) + X i := fun i => by rw [coe_eval₂Hom, eval₂_X]
  beta_reduce
  rw [continuous_eval_mvPowerSeries_ext (e' := (MvPowerSeries.map S.subtype).comp (eval₂Hom cι hb)) c1 (Continuous.comp (g := MvPowerSeries.map S.subtype) (continuous_pi fun t => continuous_subtype_val.comp (continuous_apply t)) cE) fun i => by
    have := e1 i
    simp only [RingHom.comp_apply, xE, map_add, map_mul, map_one, map_C, map_X, Subring.subtype_apply, d, map_sub] at this ⊢
    linear_combination this, RingHom.comp_apply, Function.leftInverse_invFun inj,
    continuous_eval_mvPowerSeries_ext (e' := S.subtype.comp ((eval₂Hom ci he).comp (eval₂Hom cι hb))) c2 (continuous_subtype_val.comp ((coe_eval₂Hom ci he ▸ continuous_eval₂ ci he).comp cE)) fun i => by
    have := e2 i
    simp only [RingHom.comp_apply, xE, map_add, map_mul, map_one] at this ⊢
    simp only [coe_eval₂Hom, eval₂_X, eval₂_C, Subring.subtype_apply, d, RingHom.id_apply]
    linear_combination this]
  rfl
end ProPGrothendieck.IR
