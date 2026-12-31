import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Multiplicative Filter Topology
open scoped MvPowerSeries.WithPiTopology Pointwise
variable {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V] {x : I → V}
variable (p x) in
def ThirdAuxCondition : Prop := ∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ v : I → D, ∃! t : V →* D, IsLocallyConstant t ∧ ∀ i, t (x i) = v i
variable [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] (hV : ProP p V)
include hV
variable (fv : ThirdAuxCondition p x)
include fv
end ProPGrothendieck.MotivicMarkedExtensions.G
