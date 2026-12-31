import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.FiniteLevel
import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.Compactness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.IdentityTheoremStatement

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries
  Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem taylor_eval_zero_eq_iota_constantCoeff {h : ℕ} (f : padicIntMvPowerSeries p h) :
    padicSeriesTaylorCoeff p 0 f 0 = (rankOneBaseCp p).ι (constantCoeff f) := by
  classical
  unfold padicSeriesTaylorCoeff
  rw [tsum_eq_single 0 (fun J hJ => ?_)]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · obtain ⟨i, hi⟩ : ∃ i, J i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hJ (Finsupp.ext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero]

theorem isTorsionPointOfLevel_zero {h : ℕ} (n : ℕ) : isTorsionPointOfLevel p n (0 : Fin h → ℂ_[p]) :=
  fun i => by simp

theorem rankOneBaseCp_iota_injective₂ : Function.Injective (rankOneBaseCp p).ι :=
  (AddMonoidHomClass.isometry_of_norm (rankOneBaseCp p).ι AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe).injective

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
