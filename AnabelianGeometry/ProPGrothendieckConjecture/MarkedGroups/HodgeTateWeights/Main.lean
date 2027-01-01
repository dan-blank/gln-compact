import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.EigenvalueSum
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.WeightSpan

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C
open scoped Kronecker
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {r : E →* padicAbsGaloisGroup p} (c : Continuous r)
include c
theorem isOpenQuotientMap_rangeRestrict : IsOpenQuotientMap r.rangeRestrict :=
  have k : Continuous r.rangeRestrict := c.subtype_mk _
  have := r.rangeRestrict_surjective.compactSpace k
  ⟨r.rangeRestrict_surjective, k, r.rangeRestrict.isOpenMap_of_sigmaCompact r.rangeRestrict_surjective k⟩
theorem ht_open (o : IsOpen (r.range : Set (padicAbsGaloisGroup p))) : IsOpenMap r := o.isOpenMap_subtype_val.comp (isOpenQuotientMap_rangeRestrict c).isOpenMap
theorem ht_ev (o : IsOpen (r.range : Set (padicAbsGaloisGroup p))) (H : Subgroup (padicInertiaSubgroup p)) {P : E → Prop} (h : ∀ᶠ e in 𝓝 1, P e) : ∀ᶠ t : H in 𝓝 1, ∃ e, P e ∧ r e = t.1.1 := by
  have := (ht_open c o).image_mem_nhds h
  rw [map_one] at this
  exact (continuous_subtype_val.comp continuous_subtype_val).tendsto' (1 : H) 1 rfl this
end
end ProPGrothendieck.MarkedSurfaceGroups
