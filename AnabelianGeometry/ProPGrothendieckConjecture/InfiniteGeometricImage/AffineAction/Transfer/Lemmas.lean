import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Steps.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CentralExtension
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CommutingElements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PrimitiveRootExponent
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CanonicalSubgroupNorm

noncomputable section
namespace ProPGrothendieck.SO.A
open MulAction Subgroup Topology Filter Multiplicative AbsoluteGrothendieck.SecondMomentDistributions PadicInt ProPGrothendieck.SO.V
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B]
variable (p) in
abbrev hzQ := ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup
instance : DiscreteTopology (hzQ p) := QuotientAddGroup.discreteTopology (by convert IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero using 1; ext; simp)
variable [MeasureValuedCocycles.Pf B] {t : Finset B} (pr : ProP p B) (de : Dense (Subgroup.closure (t : Set B) : Set B)) {F : Subgroup B} (o : IsOpen (F : Set B)) (fr : IsFreeProPQuotient p (⊥ : Subgroup F))
include pr de o fr
end ProPGrothendieck.SO.A
