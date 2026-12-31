import GaussianModel.Foundations.CompactLieGroups.Basic
import GaussianModel.Foundations.CompactLieGroups.RankOne.CentralExtension
import GaussianModel.Foundations.CompactLieGroups.RankOne.Subgroups

namespace GaussianFoundations.Lie
open Topology Function Subgroup
open Set hiding center centralizer mem_center_iff
variable {G H : Type} [Group G] [TopologicalSpace G] [T2Space G] [Group H] [TopologicalSpace H] [T2Space H]

variable [IsTopologicalGroup G] [CompactSpace G]

variable [IsLie G]

theorem isOpen_sup_centralizer {K : Subgroup G} (c : IsClosed (K : Set G)) :
    IsOpen ((K ⊔ centralizer K).subgroupOf (normalizer K) : Set (normalizer (K : Set G))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 c.isCompact
  let E := embedded K
  refine isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [E.trace.eventually_inner E.ρ E.cont E.unit (fun z => (K.normalizerMonoidHom z).toMonoidHom)
    (.subtype_mk (f := fun p : normalizer (K : Set G) × K => p.1.1 * p.2.1 * p.1.1⁻¹) (by fun_prop) _) (o := 1) (by simp)] with z ⟨a, h⟩
  refine mem_subgroupOf.2 ((Subgroup.mul_mem_cancel_left _ (mem_sup_left a.2)).1 (mem_sup_right fun x m => ?_))
  have : z.1 * x * z.1⁻¹ = a.1⁻¹ * x * a := congr($(E.inj (h ⟨x, m⟩)).1)
  simpa [mul_assoc] using congr(a.1 * $this.symm * z.1)

end GaussianFoundations.Lie
