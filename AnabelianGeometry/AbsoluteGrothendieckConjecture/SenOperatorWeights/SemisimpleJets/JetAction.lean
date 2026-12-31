import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SemisimpleJets.TorsionPointJets
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.PrimitiveRow
import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.SemilinearReduction

namespace AbsoluteGrothendieck.OpenSubgroupModule.Jet
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem inertia_smul_smul_pi₂ {ι : Type} (σ : padicInertiaSubgroup p) (c : ℂ_[p]) (y : ι → ℂ_[p]) : σ • (c • y) = (σ • c) • (σ • y) :=
  funext fun i => smul_mul' σ c (y i)

theorem inertia_smul_zero_pi₂ {ι : Type} (σ : padicInertiaSubgroup p) : σ • (0 : ι → ℂ_[p]) = 0 := smul_zero σ
theorem inertia_smul_sum_pi₂ {ι κ : Type} [Fintype κ] (σ : padicInertiaSubgroup p) (x : κ → ι → ℂ_[p]) : σ • ∑ q, x q = ∑ q, σ • x q :=
  Finset.smul_sum
variable (M : Dat p) {ζ : Fin M.h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) (k : ℕ)

include hζ
end
end AbsoluteGrothendieck.OpenSubgroupModule.Jet
