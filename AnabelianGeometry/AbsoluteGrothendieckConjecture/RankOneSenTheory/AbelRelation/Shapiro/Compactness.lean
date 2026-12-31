import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.TorsionPoints

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem tay_close {h : ℕ} {z : Fin h → ℂ_[p]} (hz : ∀ i, ‖z i‖ < 1) {r ε : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hzr : ∀ i, ‖z i‖ ≤ r) {N : ℕ} (hN : r ^ N < ε / 2) (hε : 0 < ε)
    (f g : padicIntMvPowerSeries p h) (hfg : ∀ J ∈ multiIndicesDegreeLe h N, ‖coeff J f - coeff J g‖ < ε / 2) :
    ‖padicSeriesTaylorCoeff p z f 0 - padicSeriesTaylorCoeff p z g 0‖ < ε := by
  rw [← polydiscEvalRingHom_apply z hz, ← polydiscEvalRingHom_apply z hz, ← map_sub,
    polydiscEvalRingHom_apply z hz, taylorSeries_apply_eq_taylorCoeffAt]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le fun J => ?_) (half_lt_self hε)
  have ht := norm_taylorCoeffAt_term_le hr0 hzr (MvPowerSeries.map (rankOneBaseCp p).ι (f - g)) 0 J
  have h0 : multiIndexTotalDegree (0 : Fin h →₀ ℕ) = 0 := by rw [multiIndexTotalDegree_eq_sum]; simp
  rw [h0, pow_zero, mul_one, coeff_map, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, map_sub] at ht
  refine ht.trans ?_
  by_cases hJ : J ∈ multiIndicesDegreeLe h N
  · calc ‖coeff J f - coeff J g‖ * r ^ multiIndexTotalDegree J ≤ ‖coeff J f - coeff J g‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr1.le) (norm_nonneg _)
      _ ≤ ε / 2 := by rw [mul_one]; exact (hfg J hJ).le
  · rw [mem_multiIndicesDegreeLe_iff, not_le] at hJ
    calc ‖coeff J f - coeff J g‖ * r ^ multiIndexTotalDegree J ≤ 1 * r ^ N :=
          mul_le_mul (PadicInt.norm_le_one _) (pow_le_pow_of_le_one hr0.le hr1.le hJ.le)
            (pow_nonneg hr0.le _) zero_le_one
      _ ≤ ε / 2 := by rw [one_mul]; exact hN.le

theorem exists_mem_of_antitone_isClosed {h : ℕ} (K : ℕ → Set ((Fin h →₀ ℕ) → ℤ_[p]))
    (hanti : ∀ n, K (n + 1) ⊆ K n) (hne : ∀ n, (K n).Nonempty) (hcl : ∀ n, IsClosed (K n)) :
    ∃ b, ∀ n, b ∈ K n := by
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hanti hne
    (hcl 0).isCompact hcl
  exact ⟨b, Set.mem_iInter.1 hb⟩

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
