import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.TateWeights

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SeriesGrowthTranscendence
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
theorem wd_open {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (f : G →* H) (c : Continuous f) (o : IsOpen (f.range : Set H)) : IsOpenMap f := by
  have c' : Continuous f.rangeRestrict := c.subtype_mk _
  exact o.isOpenMap_subtype_val.comp (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c'.isClosedMap.isQuotientMap c' f.rangeRestrict_surjective)).isOpenMap
theorem wd_orb {G E : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (j : G →* E) (κ : E →* MulAut G)
    (c : Continuous j) (i : Function.Injective j) (h : ∀ e q, j (κ e q) = e * j q * e⁻¹) : Continuous fun z : E × G => κ z.1 z.2 := by
  rw [(c.isClosedEmbedding i).isInducing.continuous_iff]
  have : (j ∘ fun z : E × G => κ z.1 z.2) = fun z => z.1 * j z.2 * z.1⁻¹ := funext fun z => h _ _
  rw [this]
  fun_prop
end ProPGrothendieck.MarkedSurfaceGroups
