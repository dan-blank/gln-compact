import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.SplitPartDescentLemmas
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.PolarDivisorSum
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.NormalPartExtension
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.MatrixForm
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.PointPullback
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Module Submodule
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {F U O : Subgroup Y.Q} {ψ χ : Pt p U} {c : U → ℂ_[p]}
variable (G) in
def isNontrivialOnVertices (ψ : Pt p U) : Prop := ψ ≠ 1 ∧ ∀ F, IsVertexSubgroup G F → ¬ F.subgroupOf U ≤ ψ.ker
variable (h : IsOpenAbelianQuotient O U)
end ProPGrothendieck.SO.U
