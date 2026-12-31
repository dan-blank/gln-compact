import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogBoundedDerivation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmAction

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def multiplicativeInvariantDeriv {h : ℕ} (i : Fin h) (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h := (1 + X i) * pderiv (R := ℂ_[p]) i f

def logCoordDeriv {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (k : Fin (d + 1 + e))
    (f : padicComplexPowerSeries p (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  ∑ i, C (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix c up i k) * multiplicativeInvariantDeriv p i f

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
