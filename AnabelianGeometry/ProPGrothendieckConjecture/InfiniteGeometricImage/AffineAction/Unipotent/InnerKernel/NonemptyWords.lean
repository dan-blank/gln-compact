import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.LieAlgebra.Rational
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.LongWords
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.OperatorMatrixPairs

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Module Matrix ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
section
variable {p : ℕ} [Fact p.Prime] {M : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] {u v B : M}
variable [IsUltrametricDist M]
variable [FiniteDimensional ℚ_[p] M] {G : Type} [Group G] [TopologicalSpace G] {ρ : G →* M}
variable (p) in
def logOfSubgroupElement (ρ : G →* M) (D : Subgroup G) : {z : G × M // z.1 ∈ D ∧ laL p (ρ z.1) z.2} → M := fun z => z.1.2
variable (c : Continuous ρ) (D : Subgroup G) [CompactSpace D]
include c
end
end ProPGrothendieck.SO.A.U
