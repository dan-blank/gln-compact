import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.PowerSeriesOperator
import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenEquivariance.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.RankAdditivity

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator

open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem map_mem_tateAlgebraEqualRadius (h : ℕ) (n : ℕ) (f : padicIntMvPowerSeries p h) :
    MvPowerSeries.map (GaussFieldAbelConverse.zc p) f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p n) := by
  have hr := AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) n
  rw [← AbsoluteGrothendieck.W71.Ch.rankOneBaseCp_iota_eq_zc]
  exact AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.map_padicInt_mem_tateAlgebra (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).1 (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).2 f

theorem oMod_trivial_rank_one {h : ℕ} (act : OpenInertiaAction p h) :
    IsContinuousMatrixCocycle p act (fun _ : padicInertiaSubgroup p => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) := by
  refine ⟨rfl, fun σ _ τ _ => ?_, fun k => Eventually.of_forall fun σ _ i j => ?_⟩
  · rw [Matrix.map_one _ (OpenGroupFoxCalculus.openActionSubst_map_zero act σ) (OpenGroupFoxCalculus.openActionSubst_map_one act σ), Matrix.one_mul]
  · rw [sub_self]
    exact Submodule.zero_mem _

theorem inertia_action_map_one {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) : semilinearSeriesAction₂ p act σ 1 = 1 := by
  have e := AbsoluteGrothendieck.W71.Ch.map_substAction_eq_inertiaAction_map act σ (1 : padicIntMvPowerSeries p h)
  rw [OpenGroupFoxCalculus.openActionSubst_map_one, map_one] at e
  exact e.symm

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator
