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
variable {p : ℕ} {B S X M N : Type} [Group B] [TopologicalSpace B] [TopologicalSpace S] [MulAction B S] [AddCommGroup M] [AddCommGroup N] {ρ : Representation ℤ B M} {τ : Representation ℤ B N}
  [MeasureValuedCocycles.Pf B] [ContinuousSMul B S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]
variable [TopologicalSpace X] [DiscreteTopology X] [Fintype X] [MulAction B X] [ContinuousSMul B X]
variable (X M) in
def sm : LocallyConstant X M →+ M := .mk' (∑ q, · q) fun _ _ => Finset.sum_add_distrib
variable (X ρ) in
omit [MeasureValuedCocycles.Pf B] [DiscreteTopology X] in
theorem sum_map_equivariant (g m) : sm X M (fn X ρ g m) = ρ g (sm X M m) := (Equiv.sum_comp (toPerm g⁻¹) fun q => ρ g (m q)).trans (map_sum _ _ _).symm
open Classical in
def sg (x : X) : M →+ LocallyConstant X M := .mk' (fun m => ⟨Pi.single x m, .of_discrete _⟩) fun _ _ => LocallyConstant.ext (congrFun (Pi.single_add ..))
theorem sm_apply_sg (x : X) (m : M) : sm X M (sg x m) = m := by simp [sm, sg]
variable [Fact p.Prime] {t : Finset B} (pr : ProP p B) (de : Dense (Subgroup.closure (t : Set B) : Set B)) {F : Subgroup B} (o : IsOpen (F : Set B)) (n : F.Normal) (fr : IsFreeProPQuotient p (⊥ : Subgroup F)) (h : IsSmoothPrimaryTorsion p ρ)
include pr de o n fr h
end ProPGrothendieck.SO.A
