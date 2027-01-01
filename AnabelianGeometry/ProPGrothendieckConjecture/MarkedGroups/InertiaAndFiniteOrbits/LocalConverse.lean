import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ConjugateOnInvariants
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointsOnLines
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (κ : E →* MulAut Q) (r : E → padicAbsGaloisGroup p) (S : Subgroup E)
variable [IsTopologicalGroup Q]
variable {κ} in
theorem forall_openSubgroup_conj_notMem_iff_not_finiteOrbit {j : Q →* E} (i : Function.Injective j) (c : ∀ e q, j (κ e q) = e * j q * e⁻¹) (y : Q) :
    (∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, e * j y * e⁻¹ ∉ (ProcyclicUniformWeights.Cyc (q * y * q⁻¹)).map j) ↔ ¬ HasFiniteOrbitUnder κ Set.univ y := by
  simp only [HasFiniteOrbitUnder, ← c, Subgroup.mem_map_iff_mem i, Set.mem_univ, forall_const, not_exists, not_forall, exists_prop]
variable [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E]
end
theorem isOpen_image_inter_of_isOpen_map {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] {f : G →* H} (c : Continuous f)
    {A : Subgroup G} (a : IsClosed (A : Set G)) (o : IsOpen (A.map f : Set H)) {U : Set G} (u : IsOpen U) : IsOpen (f '' (A ∩ U)) := by
  have := isCompact_iff_compactSpace.1 a.isCompact
  have : CompactSpace A := this
  have c' : Continuous (f.subgroupMap A) := (c.comp continuous_subtype_val).subtype_mk _
  convert o.isOpenMap_subtype_val _ ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (c'.isClosedMap.isQuotientMap c' (f.subgroupMap_surjective A))).isOpenMap _ (u.preimage continuous_subtype_val)) using 1
  ext y
  exact ⟨fun ⟨x, m, e⟩ => ⟨_, ⟨⟨x, m.1⟩, m.2, rfl⟩, e⟩, fun ⟨_, ⟨x, m, rfl⟩, e⟩ => ⟨x, ⟨x.2, m⟩, e⟩⟩
end ProPGrothendieck.MarkedSurfaceGroups
