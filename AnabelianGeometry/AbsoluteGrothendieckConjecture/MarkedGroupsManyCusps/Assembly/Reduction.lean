import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverse
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeThreeEquations
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FoxData
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.MagnusSeries
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeTwoSpanning
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.ActionOnCoordinates
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Eigenfunctions
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthOneEigenvalues
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FoxMagnusCoordinates
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetDerivative
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeUnique
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SymmetricPart
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SurfaceRelatorCoordinates
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeThreeAlgebra
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.BlockDiagonalisable
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Twist
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Frames
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeCommutes
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.EigenCovectors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FixedVectorsSpan
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.KernelLemma
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.RelatorFixed
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthTwoBlock
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.TruncatedTensorDerivation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Assembly
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.MinorBound
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.ProjectorRank
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.KernelFromRows
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TraceOfWeights
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.WeightRowsDerivative
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.FibreRows
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.MinorsTateAlgebra
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EvaluationOfMinors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CauchyBinetVanishing
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CuspFoxDerivatives
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EigenRelation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.RingDerivative
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.LeibnizRule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.IntegralEigenvectors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Contraction.AugmentationBound
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LogarithmStableSubspace
namespace AbsoluteGrothendieck.MagnusFoxCusps.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps

variable (p : ℕ) [Fact p.Prime]

theorem basis_hypothesis_of_presentation_hypothesis (hF : SurfaceGeneratorsFreeBasis p) {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V]
    [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V] {ρ : H0 →* MulAut V} {g m : ℕ} {α β : Fin g → V}
    {x : Fin (m + 1) → V} {e : Multiplicative ℤ_[p] →* V} (hP : MarkedGroupHypotheses p H0 V ρ α β x e) :
    IsFreeProPContinuousAction p H0 V ρ (bs α β x) :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hF H0 V ρ g m α β x e hP, hP.2.2.2.2.1⟩

theorem derivTensorSumMarkedBasis_of_anyBasis (hF : SurfaceGeneratorsFreeBasis p) (h : DerivTensorSumAnyBasis p) : DerivTensorSumMarkedBasis p :=
  fun H0 V _ _ _ _ _ _ ρ g m α β x _ μ A Θ hg =>
    h H0 V ρ (g * 2 + m) (bs α β x) μ A Θ ⟨basis_hypothesis_of_presentation_hypothesis p hF hg.1, hg.2.1, hg.2.2.1, hg.2.2.2⟩

theorem diagonalisableIntegerLengthTwo_of_blocks (hFOX : ExistsFoxData p) (hNAT : SenDerivativeProperty p) (hprojDerivVanish : ProjDerivProjVanishes p) (hG4 : G4N_Cut p)
    (hG6 : G6N_Cut p) (hG2 : DerivTensorSumMarkedBasis p) (hG3 : LengthOneBlockDiagonalisable p) (hG5 : DerivSymmetricPart p) : DiagonalisableIntegerLengthTwo p := by
  intro H0 V _ _ _ _ _ _ ρ g m α β x e hP μ hμ A hA
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative (p := p) (nonemptyWordLe (g * 2 + m) 2) H0 A hP.1 hP.2.1 hA.2.2
  have hg : MagnusDerivativeDataMarkedBasis p H0 V ρ α β x e μ A Θ := ⟨hP, hμ, hA, hΘ⟩
  obtain ⟨h2a, h2b⟩ := hG2 H0 V ρ g m α β x e μ A Θ hg
  have h4 := hG4 hFOX hprojDerivVanish hNAT H0 V ρ g m α β x e hP μ A Θ hμ hA hΘ
  have h6 := hG6 hNAT H0 V ρ g m α β x e hP μ A Θ hμ hA hΘ h4
  have h3 := hG3 H0 V ρ g m α β x e μ A Θ hg
  refine ⟨H0, hP.2.1, le_rfl, Θ, hΘ, ?_, h3⟩
  exact wordBlockMatrix_diagonalisable (p := p) (g * 2 + m) Θ h2a h2b h3 (fun y hy => (h4 y hy).2)
    (hG5 H0 V ρ g m α β x e μ A Θ hg) h6

theorem action_eigenvectors_of_operator_eigenvectors : senConverseIntWeights p :=
  H_of_pieces p (derivOfCyclotomicTwist_holds (p := p)) (existsFramesAtEveryLevel_holds (p := p)) (derivCommutesWithAction_holds (p := p))
    (logStableImpPowStable_holds (p := p)) (stableSubspaceSpannedByFixed_holds (p := p)) (senKernelLemmaOfFrame_holds (p := p)) (senConverseOfKernelInvariants_holds (p := p))

end AbsoluteGrothendieck.MagnusFoxCusps.Top
