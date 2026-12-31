import AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.FoxDerivativeIdentity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.Composition
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.RelationModule.FreeBasis
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.RestrictedAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Main

namespace AbsoluteGrothendieck.OpenSubgroupModule.ConjugationAction₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W71.Ex AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def conjugatedAction₄ (X : Ctx p) (w : X.Ph) : X.H0 →* MulAut X.Ph :=
  (MulAut.conj (MulAut.conj w)).toMonoidHom.comp X.ρt

end
end AbsoluteGrothendieck.OpenSubgroupModule.ConjugationAction₂
