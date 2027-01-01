import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.IntermediateStatements
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Statement
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerTransport.GroupIsomorphism
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspClasses.Main
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.Notation
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Existence.WeightOneForms
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.PullbackForms
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.GaloisConjugationTwist
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupSteps.EtaGrowth
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Statement

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)
open AbsoluteGrothendieck.L1 (IsCurve1)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def DescentFromOpenSubgroupToExtensionAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ3 : G3 →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → 2 ≤ g → SmoothCurveNoNode.Sct π (MulEquiv.refl π.ker) ρ3 →
    IsCurve1 p ρ3 (Fin.elim0 : Fin 0 → π.ker) g → CrossedProductExtension.IsCurveE p π.ker.subtype π (Fin.elim0 : Fin 0 → π.ker) g

def Dsc_Of_atEveryPrime : Prop := CurveGroupIsomorphisms.GroupActionDescentToFieldAtEveryPrime p True → DescentFromOpenSubgroupToExtensionAtEveryPrime p

def Conv_Of_atEveryPrime : Prop := AbsoluteGrothendieck.ClosedSurfaceTowers.N.SmoothCurveGroupNoNodeAtEveryPrime p → LocalConverseProPExtensionAtEveryPrime p

end

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct
