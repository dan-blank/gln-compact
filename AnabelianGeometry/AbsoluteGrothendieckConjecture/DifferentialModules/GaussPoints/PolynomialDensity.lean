import AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ContinuousExtension

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}

theorem exists_mvPolynomial_gaussNorm_kill_sub_le {ρ : Fin (m + 1) → ℝ} (S : Fin (m + 1) → Prop) {f : PS m CC} (hf : Cv S ρ f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MvPolynomial (Fin (m + 1)) CC, kill S (P : PS m CC) = P ∧ polyradiusGaussNorm ρ (kill S f - (P : PS m CC)) ≤ δ := by
  classical
  have hfin : {t : Fin (m + 1) →₀ ℕ | ¬ ‖MvPowerSeries.coeff t (kill S f)‖ * t.prod (ρ · ^ ·) < δ}.Finite :=
    Filter.eventually_cofinite.mp (Filter.Tendsto.eventually hf (gt_mem_nhds hδ))
  have hc : ∀ I, MvPowerSeries.coeff I ((∑ t ∈ hfin.toFinset,
      MvPolynomial.monomial t (MvPowerSeries.coeff t (kill S f)) : MvPolynomial (Fin (m + 1)) CC) : PS m CC) =
      if I ∈ hfin.toFinset then MvPowerSeries.coeff I (kill S f) else 0 := fun I => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  refine ⟨∑ t ∈ hfin.toFinset, MvPolynomial.monomial t (MvPowerSeries.coeff t (kill S f)), ?_, ?_⟩
  · ext I
    rw [kill_coeff, hc, kill_coeff]
    split_ifs <;> rfl
  · refine polyradiusGaussNorm_le_of_forall_le hδ.le fun t => ?_
    rw [map_sub, hc]
    split_ifs with h
    · rw [sub_self, norm_zero, zero_mul]; exact hδ.le
    · rw [sub_zero]
      rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at h
      exact h.le

end
end AbsoluteGrothendieck.DifferentialModuleFamily
