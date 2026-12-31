import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.ActionCommutes
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.EulerOperator
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MaximalIdealGaussNorms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

section Gen

variable {p : ℕ} [Fact p.Prime]

theorem gaussNorm_map_le_max_inv_pow {h k : ℕ} {f : padicIntMvPowerSeries p h} (hf : f ∈ padicSeriesMaximalIdeal p h ^ k) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    polyradiusGaussNorm (fun _ : Fin h => r) (MvPowerSeries.map (rankOneBaseCp p).ι f) ≤ (max r (p : ℝ)⁻¹) ^ k := by
  have hf' := AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.maxIdeal_pow_le_maxIdealPowBoundIdeal p h k hf
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set ρ := max r (p : ℝ)⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hr0
  have hρ1 : ρ ≤ 1 := max_le hr1 (inv_le_one_of_one_le₀ hp1)
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  refine ciSup_le fun I => ?_
  rw [AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.finsupp_prod_const_pow_eq_pow_degree r I]
  simp only [MvPowerSeries.coeff_map, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  have h1 : ‖coeff I f‖ ≤ ρ ^ (k - I.degree) := by
    have hJb : ‖coeff I f‖ ≤ (p : ℝ) ^ (-((k - I.degree : ℕ) : ℤ)) := hf' I
    rw [zpow_neg, zpow_natCast, ← inv_pow] at hJb
    exact hJb.trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
  have h2 : r ^ I.degree ≤ ρ ^ I.degree := pow_le_pow_left₀ hr0 (le_max_left _ _) _
  calc ‖coeff I f‖ * r ^ I.degree ≤ ρ ^ (k - I.degree) * ρ ^ I.degree :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ρ ^ (k - I.degree + I.degree) := (pow_add _ _ _).symm
    _ ≤ ρ ^ k := pow_le_pow_of_le_one hρ0 hρ1 (by omega)

theorem tendsto_finsupp_degree_cofinite_atTop {h : ℕ} :
    Tendsto (fun t : Fin h →₀ ℕ => t.degree) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  refine Filter.Tendsto.cofinite_of_finite_preimage_singleton fun n => ?_
  refine Set.Finite.subset (Set.Finite.pi' (ι := Fin h) (t := fun _ => Set.Iic n)
    (fun _ => Set.finite_Iic n) |>.image (fun v => Finsupp.equivFunOnFinite.symm v)) ?_
  intro t ht
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at ht
  refine ⟨fun i => t i, fun i => ?_, by simp⟩
  simp only [Set.mem_Iic]
  rw [← ht]
  exact Finsupp.le_degree i t

theorem map_padicInt_mem_tateAlgebraEqualRadius {h : ℕ} (f : padicIntMvPowerSeries p h) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    MvPowerSeries.map (rankOneBaseCp p).ι f ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  show MvPowerSeries.IsRestricted _ _
  unfold MvPowerSeries.IsRestricted
  have hlim : Tendsto (fun t : Fin h →₀ ℕ => r ^ t.degree) cofinite (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp tendsto_finsupp_degree_cofinite_atTop
  simp only [AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.finsupp_prod_const_pow_eq_pow_degree]
  refine squeeze_zero (fun t => by positivity) (fun t => ?_) hlim
  simp only [MvPowerSeries.coeff_map, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

end Gen

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
