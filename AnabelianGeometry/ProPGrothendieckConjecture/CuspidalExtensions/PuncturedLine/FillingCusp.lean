import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem exists_profinite_quotient_ker_eq {G : Type} [Group G] [TopologicalSpace G] [Pf G] (N : Subgroup G) (hn : N.Normal) (c : IsClosed (N : Set G)) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (j : G →ₜ* E), Function.Surjective j ∧ j.toMonoidHom.ker = N := by
  have td : TotallyDisconnectedSpace (G ⧸ N) := by
    rw [totallyDisconnectedSpace_iff_connectedComponent_one]
    refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun x hx => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    by_contra h
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (c.isOpen_compl.preimage (continuous_id.inv.mul (continuous_const (y := g)))) (by simpa using h)
    have ho : IsOpen (U.toSubgroup.map (QuotientGroup.mk' N) : Set (G ⧸ N)) := QuotientGroup.isOpenMap_coe _ U.isOpen
    obtain ⟨u, hu, e⟩ := IsClopen.connectedComponent_subset ⟨Subgroup.isClosed_of_isOpen _ ho, ho⟩ (one_mem _) hx
    exact hU hu (QuotientGroup.eq.1 e)
  exact ⟨G ⧸ N, _, _, {}, ⟨QuotientGroup.mk' N, continuous_quot_mk⟩, QuotientGroup.mk'_surjective N, QuotientGroup.ker_mk' N⟩

end ProPGrothendieck.CuspidalExtension
