import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Filter
open scoped Pointwise Matrix
section
variable {L L₀ : Type} [Field L] [Field L₀] {R : ValuationSubring L} {r : L → L₀}
theorem valuation_lt_one_iff_zero_or_inv_not_mem {f : L} : R.valuation f < 1 ↔ f = 0 ∨ f⁻¹ ∉ R := by
  by_cases h : f = 0
  · simp [h]
  · rw [← R.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ (zero_lt_iff.2 (by simpa))]; simp [h]
theorem valuation_eq_one_iff_mem_and_ne_zero_and_inv_mem {f : L} : R.valuation f = 1 ↔ f ∈ R ∧ ¬ (f = 0 ∨ f⁻¹ ∉ R) := by
  rw [← valuation_lt_one_iff_zero_or_inv_not_mem, ← R.valuation_le_one_iff, le_antisymm_iff, not_lt]
theorem kp_of_unique_gs {k : Type} [Field k] [Algebra k L] {O : ValuationSubring k} {x : L} (τ : L ≃+* L) (σ : k → k) (h : ∀ a, τ (algebraMap k L a) = algebraMap k L (σ a))
    (o : ∀ a, σ a ∈ O ↔ a ∈ O) (hx : τ x = x) (u : ∀ R', LiesOverGaussPoint O x R' ↔ R' = R) : PreservesValuationSubring₃ τ R := by
  obtain ⟨g1, g2⟩ := (u R).2 rfl
  have m : ∀ z, z ∈ R.comap τ.toRingHom ↔ τ z ∈ R := fun _ => Iff.rfl
  have := (u (R.comap τ.toRingHom)).1 ⟨fun a => by rw [m, h, g1, o], fun a ha => by
    rw [valuation_eq_one_iff_mem_and_ne_zero_and_inv_mem, m, m, map_inv₀, ← map_eq_zero_iff τ τ.injective, ← valuation_eq_one_iff_mem_and_ne_zero_and_inv_mem, map_sub, hx, h]
    exact g2 _ ((o a).2 ha)⟩
  exact fun z => by rw [← m, this]
theorem residue_eq_iff_valuation_sub_lt_one₃ (h : NodalCurveReduction.IsResidueMap₂ R r) {z w : L} (a : z ∈ R) (b : w ∈ R) : r z = r w ↔ R.valuation (z - w) < 1 := by
  have := h.add _ (sub_mem a b) _ b
  rw [sub_add_cancel] at this
  rw [← h.ker _ (sub_mem a b), this, add_eq_right]
theorem exists_residue_ringAut_of_preserves (h : NodalCurveReduction.IsResidueMap₂ R r) (τ : L ≃+* L) (k : PreservesValuationSubring₃ τ R) : ∃ τ₀ : RingAut L₀, ∀ z ∈ R, τ₀ (r z) = r (τ z) := by
  choose l l1 l2 using h.sur
  have e : ∀ τ : L ≃+* L, PreservesValuationSubring₃ τ R → ∀ z ∈ R, r (τ (l (r z))) = r (τ z) := fun τ k z m => by
    rw [residue_eq_iff_valuation_sub_lt_one₃ h ((k _).2 (l1 _)) ((k _).2 m), ← map_sub, valuation_lt_one_iff_zero_or_inv_not_mem, ← map_inv₀, k, map_eq_zero_iff τ τ.injective, ← valuation_lt_one_iff_zero_or_inv_not_mem, ← residue_eq_iff_valuation_sub_lt_one₃ h (l1 _) m, l2]
  have k' : PreservesValuationSubring₃ τ.symm R := fun z => by rw [← k, τ.apply_symm_apply]
  refine ⟨⟨⟨fun y => r (τ (l y)), fun y => r (τ.symm (l y)), fun y => ?_, fun y => ?_⟩, fun y y' => ?_, fun y y' => ?_⟩, e τ k⟩
  · exact (e _ k' _ ((k _).2 (l1 y))).trans (by rw [τ.symm_apply_apply, l2])
  · exact (e _ k _ ((k' _).2 (l1 y))).trans (by rw [τ.apply_symm_apply, l2])
  · have := e τ k _ (mul_mem (l1 y) (l1 y'))
    rwa [h.mul _ (l1 y) _ (l1 y'), l2, l2, map_mul, h.mul _ ((k _).2 (l1 y)) _ ((k _).2 (l1 y'))] at this
  · have := e τ k _ (add_mem (l1 y) (l1 y'))
    rwa [h.add _ (l1 y) _ (l1 y'), l2, l2, map_add, h.add _ ((k _).2 (l1 y)) _ ((k _).2 (l1 y'))] at this
end
end ProPGrothendieck.SurfaceActionWeightCriterion
