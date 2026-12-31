import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.FreeBasis

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative Filter PadicInt AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsUniversalNormHom IsFreeProPQuotient)
variable {p : ℕ} {G H A : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {U O : Subgroup G} {s : Finset G}
instance normality_property : (DetectingSubgroupsIntersection p G).Normal := ⟨fun _ m g => mem_sInf.2 fun U h => h.1.conj_mem _ (mem_sInf.1 m U h) g⟩
variable [MeasureValuedCocycles.Pf G]
variable [hp : Fact p.Prime] (pr : ProP p G) (de : Dense (Subgroup.closure (s : Set G) : Set G))
include pr de
omit pr de hp
variable [AddCommGroup A] [TopologicalSpace A] [ContinuousAdd A] (o : IsOpen (O : Set G)) {N : Subgroup O} (n : IsOpen (N : Set O)) [O.FiniteIndex]
include o n
end ProPGrothendieck.SO.V
