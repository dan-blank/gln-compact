import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Main

noncomputable section

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology

namespace AbsoluteGrothendieck.MultivariableSenOperator.Inst

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

variable {c : padicInertiaSubgroup p → ℤ_[p]}

theorem continuous_algebraMap_padic_padicComplex₂ : Continuous (algebraMap ℚ_[p] ℂ_[p]) :=
  AddMonoidHomClass.continuous_of_bound (algebraMap ℚ_[p] ℂ_[p]) 1
    (fun x => by rw [padicComplex_norm_algebraMap, one_mul])

end AbsoluteGrothendieck.MultivariableSenOperator.Inst
