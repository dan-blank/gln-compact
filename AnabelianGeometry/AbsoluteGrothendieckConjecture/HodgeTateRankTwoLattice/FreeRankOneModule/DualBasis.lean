import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.KummerExtension.CocycleExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.TaylorCoefficientAction

noncomputable section

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt

variable {p : ℕ} [Fact p.Prime]

theorem continuous_addHom_map_padic_smul₂ {h : ℕ} (f : padicRationalSpace p h →+ ℂ_[p]) (hf : Continuous f) (t : ℚ_[p])
    (v : padicRationalSpace p h) : f (t • v) = algebraMap ℚ_[p] ℂ_[p] t * f v := by
  have h1 : Continuous fun t : ℚ_[p] => f (t • v) := hf.comp (continuous_id.smul continuous_const)
  have h2 : Continuous fun t : ℚ_[p] => algebraMap ℚ_[p] ℂ_[p] t * f v :=
    AbsoluteGrothendieck.MultivariableSenOperator.Inst.continuous_algebraMap_padic_padicComplex₂.mul continuous_const
  have := (Padic.denseRange_ratCast p).equalizer h1 h2 (funext fun q => by
    simp only [Function.comp_apply]
    rw [Rat.cast_smul_eq_qsmul ℚ_[p] q v, map_rat_smul f q v, map_ratCast, Rat.smul_def])
  exact congrFun this t

theorem continuous_addHom_eq_sum_single {h : ℕ} (f : padicRationalSpace p h →+ ℂ_[p]) (hf : Continuous f) (v : padicRationalSpace p h) :
    f v = ∑ i, algebraMap ℚ_[p] ℂ_[p] (v i) * f (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [continuous_addHom_map_padic_smul₂ f hf]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

variable {e : ℕ} (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p]))

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
