import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.OpenSubgroupPresentation
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LocalConverse

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)
section
variable {p : ℕ} [Fact p.Prime] {Q Q' : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group Q'] [TopologicalSpace Q'] [IsTopologicalGroup Q']
theorem self_mem_procyclic₃ (c : Q) : c ∈ Cyc c := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers c)
theorem procyclic_le_of_isClosed₃ {c : Q} {D : Subgroup Q} (o : IsClosed (D : Set Q)) (h : c ∈ D) : Cyc c ≤ D := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h) o
theorem map_mem_cyc_of_mem_cyc (k : Q →* Q') (h : Continuous k) {x z : Q} {y : Q'} (hx : k x ∈ Cyc y) (hz : z ∈ Cyc x) : k z ∈ Cyc y :=
  procyclic_le_of_isClosed₃ (D := (Cyc y).comap k) ((Subgroup.isClosed_topologicalClosure _).preimage h) hx hz
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem mem_conjSubgroup_iff₁₂ {f u : Q} {X : Subgroup Q} : u ∈ cj f X ↔ f⁻¹ * u * f ∈ X := by
  rw [cj, Subgroup.mem_map_equiv]; simp
theorem mem_procyclic_conj_iff₄ {f u x : Q} : u ∈ Cyc (f * x * f⁻¹) ↔ f⁻¹ * u * f ∈ Cyc x := by
  have c : ∀ g : Q, Continuous (MulAut.conj g).toMonoidHom := fun g => (continuous_const.mul continuous_id).mul continuous_const
  exact ⟨fun h => by simpa using map_mem_cyc_of_mem_cyc _ (c f⁻¹) (by simpa [mul_assoc] using self_mem_procyclic₃ x) h, fun h => by simpa [mul_assoc] using map_mem_cyc_of_mem_cyc _ (c f) (self_mem_procyclic₃ _) h⟩
variable [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem exists_openNormalSubgroup_subset_of_mem_nhds₂ {U : Set Q} (h : U ∈ 𝓝 (1 : Q)) : ∃ N : OpenNormalSubgroup Q, (N : Set Q) ⊆ U :=
  let ⟨_, a, b, c⟩ := mem_nhds_iff.1 h
  (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c).imp fun _ h => h.trans a
omit [TotallyDisconnectedSpace Q]
theorem maxCyclic_level_eq_of_le {N C D : Subgroup Q} (o : IsOpen (N : Set Q)) (c : Mx p N C) (d : Mx p N D) (l : C ≤ D) : C = D := by
  obtain ⟨G, _, _, _, _, q, z, u, m, rfl⟩ := c
  obtain ⟨G', _, _, _, _, q', z', u', m', rfl⟩ := d
  obtain ⟨e, h⟩ := maxProPQuotient_unique (N.isClosed_of_isOpen o) u u'
  refine le_antisymm l (Subgroup.map_mono fun v k => ?_)
  obtain ⟨w, rfl⟩ := u.2.1 z
  have t : ∀ v, q' v ∈ Cyc z' → q v ∈ Cyc (e.symm z') := fun v k => by
    rw [← e.symm_apply_apply (q v), h]
    exact map_mem_cyc_of_mem_cyc e.symm.toMonoidHom e.symm.continuous (self_mem_procyclic₃ _) k
  exact m.2 _ (procyclic_le_of_isClosed₃ (Subgroup.isClosed_topologicalClosure _) (t w ((Subgroup.mem_map_iff_mem N.subtype_injective).1 (l ⟨w, self_mem_procyclic₃ _, rfl⟩)))) (t v k)
omit [CompactSpace Q]
theorem Mx_map_mulAut {N C : Subgroup Q} (o : IsOpenCharacteristicSubgroup N) (c : Mx p N C) (k : MulAut Q) (h : Continuous k) (h' : Continuous k.symm) : Mx p N (C.map k.toMonoidHom) := by
  obtain ⟨G, _, _, _, _, q, z, u, m, rfl⟩ := c
  let g : N →* N := (k.symm.toMonoidHom.comp N.subtype).codRestrict N fun v => o.2 _ h' v v.2
  refine ⟨G, _, _, ‹_›, ‹_›, q.comp g, z, ⟨u.1.comp ((h'.comp continuous_subtype_val).subtype_mk _), u.2.1.comp fun v => ⟨⟨k v, o.2 _ h v v.2⟩, Subtype.ext (k.symm_apply_apply v)⟩,
    fun v => (maxProPQuotient_eq_one_iff_mem_pResidual u _).trans (.trans ⟨fun a => ?_, map_mem_pResidual k.symm.toMonoidHom h' (o.2 _ h')⟩ (mem_pResidual_iff v))⟩, m, ?_⟩
  · simpa [g] using map_mem_pResidual k.toMonoidHom h (o.2 _ h) a
  · ext v
    rw [Subgroup.mem_map_equiv]
    refine ⟨fun ⟨w, a, b⟩ => ?_, fun ⟨w, a, b⟩ => ⟨g w, a, b ▸ rfl⟩⟩
    obtain rfl : k w = v := (k.eq_symm_apply).1 b
    refine ⟨⟨_, o.2 _ h _ w.2⟩, ?_, rfl⟩
    rwa [show w = g ⟨_, o.2 _ h _ w.2⟩ from Subtype.ext b] at a
end
end ProPGrothendieck.MarkedSurfaceGroups
