import AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.Evaluation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Substitution
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BinomialSeries

noncomputable section

namespace AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem sub_tzC {h : ℕ} (z : Fin h → ℂ_[p]) (c : ℂ_[p]) (K : Fin h →₀ ℕ) :
    taylorCoeffAt z (C c) K = coeff K (C c : MvPowerSeries (Fin h) ℂ_[p]) := by
  classical
  rw [← monomial_zero_eq_C_apply, taylorCoeffAt_monomial₂]
  by_cases hK : K = 0
  · subst hK
    simp [translatedMonomial]
  · simp only [translatedMonomial, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one]
    rw [coeff_one, coeff_monomial, if_neg hK, if_neg hK, mul_zero]

end AbsoluteGrothendieck.PolydiscTaylorSeries.Gd
