import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.OpenSubgroupModule.Jet
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def relationJetSubmodule (M : Dat p) (ζ : Fin M.h → ℂ_[p]) (j : ℕ) : Submodule ℂ_[p] (Fin M.R → padicComplexPowerSeries p M.h) :=
  Submodule.span ℂ_[p] {x | ∃ c : Fin M.f → padicComplexPowerSeries p M.h, ∀ r I, multiIndexTotalDegree I < j →
    MvPowerSeries.coeff I (x r) = MvPowerSeries.coeff I (∑ k, c k * shift p ζ (zA p (M.ρ k r)))}
end
end AbsoluteGrothendieck.OpenSubgroupModule.Jet
