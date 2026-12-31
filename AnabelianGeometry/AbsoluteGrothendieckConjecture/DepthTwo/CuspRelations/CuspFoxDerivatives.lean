import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.CrossedHomEvaluation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CrossedHomCommutators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FoxMatrices
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointEvaluation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.IdentityTheorem

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def symplecticIndexSwap (g : ℕ) : Equiv.Perm (Fin (g * 2)) :=
  (finProdFinEquiv.symm.trans ((Equiv.refl (Fin g)).prodCongr (Equiv.swap 0 1))).trans
    finProdFinEquiv

theorem symplecticIndexSwap_apply {g : ℕ} (j : Fin (g * 2)) : symplecticIndexSwap g j =
    finProdFinEquiv ((finProdFinEquiv.symm j).1, Equiv.swap (0 : Fin 2) 1 (finProdFinEquiv.symm j).2) :=
  rfl

def symplecticSign (g : ℕ) (j : Fin (g * 2)) : ℂ_[p] :=
  if (finProdFinEquiv.symm j).2 = 0 then -1 else 1

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
