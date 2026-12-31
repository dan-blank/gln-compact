import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.UnipotentCommutators
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix Filter Topology ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
section
variable {K Z ι : Type} [Field K] [AddCommGroup Z] [Module K⟦X⟧ Z] [Fintype ι] [DecidableEq ι]
def ulB (κ : Z →ₗ[K⟦X⟧] ι → K⟦X⟧) (b : ι → Z) (η : Z) : Prop := (∀ j, κ (b j) = Pi.single j 1) ∧ κ η = 0 ∧ ∀ c, ∃ g : K⟦X⟧, c = ∑ j, κ c j • b j + g • η
variable {κ : Z →ₗ[K⟦X⟧] ι → K⟦X⟧} {b : ι → Z} {η : Z} (B : ulB κ b η)
include B
end
section
variable {U : Subgroup Y.Q} {Ψ : U →* ℂ_[p]⟦X⟧}
variable {I ι : Type} [Fintype I] [Fintype ι] [DecidableEq ι] (z : I → U) (q : Matrix ι I ℂ_[p]⟦X⟧)
def cocycleCoordinates : ContinuousTwistedCocycles Ψ →ₗ[ℂ_[p]⟦X⟧] ι → ℂ_[p]⟦X⟧ := q.mulVecLin ∘ₗ leI z Ψ
variable {z q}
end
end ProPGrothendieck.SO.F
