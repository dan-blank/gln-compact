import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.Statement

open MeasureTheory Pointwise
open scoped ComplexConjugate ENNReal NNReal Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
variable {G G' Λ Λ' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LocallyCompactBorelGroup G']
  [Group Λ] [Countable Λ]

theorem haar_map {ν : G →* G'} {G₁ : Subgroup G} (o : Over ν G₁) (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant] :
    ((m.restrict G₁).map ν).IsHaarMeasure ∧ ((m.restrict G₁).map ν).IsMulRightInvariant := by
  have e : ∀ s, MeasurableSet s → ((m.restrict G₁).map ν) s = m ((G₁ : Set G) ∩ ν ⁻¹' s) := fun s hs => by
    rw [Measure.map_apply o.cont.measurable hs, Measure.restrict_apply' o.opn.measurableSet, Set.inter_comm]
  refine ⟨{ lt_top_of_isCompact := fun K hK => ?_, map_mul_left_eq_self := fun y => ?_, open_pos := fun U hU hn => ?_ }, ⟨fun y => ?_⟩⟩
  · rw [e _ hK.measurableSet]; exact (o.proper K hK).measure_lt_top
  · obtain ⟨x, hx, rfl⟩ := o.onto y
    ext s hs
    rw [Measure.map_apply (measurable_const_mul _) hs, e _ (measurable_const_mul _ hs), e _ hs, ← measure_preimage_mul m x (_ ∩ ν ⁻¹' s)]
    congr 1; ext g; simp [G₁.mul_mem_cancel_left hx]
  · obtain ⟨y, hy⟩ := hn
    obtain ⟨x, hx, rfl⟩ := o.onto y
    rw [e _ hU.measurableSet]
    exact (o.opn.inter (hU.preimage o.cont)).measure_ne_zero m ⟨x, hx, hy⟩
  · obtain ⟨x, hx, rfl⟩ := o.onto y
    ext s hs
    rw [Measure.map_apply (measurable_mul_const _) hs, e _ (measurable_mul_const _ hs), e _ hs, ← measure_preimage_mul_right m x (_ ∩ ν ⁻¹' s)]
    congr 1; ext g; simp [G₁.mul_mem_cancel_right hx]

omit [Countable Λ] in
theorem fin_terms {j : Λ →* G} (d : Disc j) {K L T : Set G} (hK : IsCompact K) (hL : IsCompact L) (hT : IsCompact T) :
    ∃ S : Finset Λ, ∀ x ∈ K, ∀ y ∈ L, ∀ γ ∉ S, x⁻¹ * j γ * y ∉ T :=
  ⟨(d _ ((hK.mul hT).mul hL.inv)).toFinset, fun x hx y hy γ hγ h => hγ <| (Set.Finite.mem_toFinset _).2 <| by
    have := Set.mul_mem_mul (Set.mul_mem_mul hx h) (Set.inv_mem_inv.2 hy)
    simpa [mul_assoc] using this⟩

omit [Countable Λ] in
theorem sum_bdd {j : Λ →* G} (d : Disc j) {K T : Set G} (hK : IsCompact K) (hT : IsCompact T) {F : G → ℂ} {C : ℝ}
    (hC : ∀ t, ‖F t‖ ≤ C) (hF : ∀ t ∉ T, F t = 0) : ∃ C' : ℝ≥0, ∀ x ∈ K, ∀ y ∈ K, ∑' γ, ‖F (x⁻¹ * j γ * y)‖ₑ ≤ C' := by
  obtain ⟨S, hS⟩ := fin_terms d hK hK hT
  refine ⟨S.card • C.toNNReal, fun x hx y hy => ?_⟩
  rw [tsum_eq_sum (s := S) fun γ hγ => by simp [hF _ (hS x hx y hy γ hγ)]]
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal C) fun γ _ => ?_).trans_eq (by simp [ENNReal.ofReal])
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC _)

end GeneralLinearForms.JacquetLanglandsSteinberg
