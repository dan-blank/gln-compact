import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.FamilyRing
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.TaylorSeries

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Matrix

noncomputable section

open Classical

def formalExp {σ K : Type} [Field K] [CharZero K] (φ : MvPowerSeries σ K) : MvPowerSeries σ K :=
  MvPowerSeries.subst (fun _ : Unit => φ) (PowerSeries.exp K)

variable {p : ℕ} [Fact p.Prime] {d f e e'' : ℕ} {Q : hodgeTateQuotient p d f e e''} {F : completeAlgClosedFieldWithAction p}
  {S : W4Base p F.Cp F.G} {O : baseLyingOverHodgeTateDatum d e Q.actB Q.cb Q.upB S} (P : familyParameters Q F S O)

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1
