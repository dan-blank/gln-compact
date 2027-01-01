import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.TowerLatticeConjugation
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx)
variable {p : ℕ} [Fact p.Prime] {X : Ctx p}

theorem isHom_ab_and_ab_surjective₂ (M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X) : (∀ i, IsHom p M.V fun y => M.ab y i) ∧ ∀ a : M.B, ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (exists_pair_foxDerivationMatrix₂ M)
  exact ⟨hP.2.2.1, hP.2.2.2.1⟩

variable (M' : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X) (V : Subgroup X.F) (hsym : ∀ v ∈ V, ∃ y : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Sym M' M', y.Conj v)

variable {M' V hsym}

variable (hnorm : ∀ v ∈ V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V)
include hnorm

variable (hsym)

variable [hN : (M'.V.subgroupOf V).Normal]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.TowerLatticeConjugation
