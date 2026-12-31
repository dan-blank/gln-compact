import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.NormaliserDefs
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.FiniteOrbitCyclicClasses
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ConjugatorNearOne

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {N : Subgroup Q}
  {g n : ℕ} {a b : Fin g → Q} {x : Fin n → Q}
omit [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem commute_map_iff_commutator_mem_pResidual {G : Type} [Group G] [TopologicalSpace G] {q : N →* G} (h : ProfiniteSurfaceGroupLocal.Up p N q) (u v : N) : q v * q u = q u * q v ↔ v.1 * u * v.1⁻¹ * u.1⁻¹ ∈ Op p N := by
  refine .trans ?_ (maxProPQuotient_eq_one_iff_mem_pResidual h (v * u * v⁻¹ * u⁻¹))
  simp [mul_inv_eq_iff_eq_mul]
theorem exists_maxCyclic_containing_level_centralizer (h : IsHyperbolicProfinitePresentation a b x) (o : IsOpen (N : Set Q)) {u : Q} (m : u ∈ N) (k : u ∉ Op p N) : ∃ C, Mx p N C ∧ ∀ v ∈ N, v * u * v⁻¹ * u⁻¹ ∈ Op p N → v ∈ C := by
  obtain ⟨G, _, _, _, _, _, _, q, g₁, n₁, a₁, b₁, y, cb, tb, hq, pp, -⟩ := exists_maxProPQuotient_hyperbolic_type p h o
  have k' := mt (maxProPQuotient_eq_one_iff_mem_pResidual hq ⟨u, m⟩).1 k
  obtain ⟨z, hz⟩ := exists_commute_iff_mem_procyclic pp k'
  have z0 := (hz _).1 rfl
  exact ⟨_, ⟨G, _, _, ‹_›, ‹_›, q, z, hq, ⟨fun e => k' (procyclic_le_of_isClosed₃ (D := ⊥) (by simp) e z0), fun c l => ProPGrothendieck.SurfaceActionWeightCriterion.cyc_le_cyc_of_mem₄ ((hz c).1 (commute_of_mem_cyc₂ (self_mem_procyclic₃ c) (l z0)))⟩, rfl⟩,
    fun v s t => ⟨⟨v, s⟩, (hz _).1 ((commute_map_iff_commutator_mem_pResidual hq _ _).2 t), rfl⟩⟩
theorem maxCyclic_level_eq_of_mem (h : IsHyperbolicProfinitePresentation a b x) (o : IsOpen (N : Set Q)) {u : Q} (m : u ∈ N) (k : u ∉ Op p N) {C D : Subgroup Q} (c : Mx p N C) (d : Mx p N D) (c' : u ∈ C) (d' : u ∈ D) : C = D := by
  obtain ⟨B, b1, b2⟩ := exists_maxCyclic_containing_level_centralizer h o m k
  have : ∀ C, Mx p N C → u ∈ C → C = B := fun C c c' => maxCyclic_level_eq_of_le o c b1 (by
    obtain ⟨G, _, _, _, _, q, z, hq, -, rfl⟩ := c
    obtain ⟨u, s, rfl⟩ := c'
    rintro _ ⟨v, t, rfl⟩
    exact b2 _ v.2 ((commute_map_iff_commutator_mem_pResidual hq _ _).1 (commute_of_mem_cyc₂ t s)))
  exact (this C c c').trans (this D d d').symm
variable [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {j : Q →* E} {κ : E →* MulAut Q}
theorem exists_maxCyclic_classFixed_of_finiteOrbit (jc : Continuous j) (ji : Function.Injective j) (kj : ∀ e x, j (κ e x) = e * j x * e⁻¹) (h : IsHyperbolicProfinitePresentation a b x) (r : IsOpenCharacteristicSubgroup N) {y : Q} (fo : HasFiniteOrbitUnder κ Set.univ y) (k : ¬ Cyc y ⊓ N ≤ Op p N) :
    ∃ C, Mx p N C ∧ ClassFixedByOpenPart κ Set.univ N C ∧ Cyc y ⊓ N ≤ C := by
  obtain ⟨u, ⟨u1, u2⟩, u3⟩ := SetLike.not_le_iff_exists.1 k
  obtain ⟨C, c1, c2⟩ := exists_maxCyclic_containing_level_centralizer h r.1 u2 u3
  have le : Cyc y ⊓ N ≤ C := fun v m => c2 v m.2 (by rw [commute_of_mem_cyc₂ m.1 u1]; simp)
  obtain ⟨O, o1, o2⟩ := (jc.isClosedEmbedding ji).isInducing.isOpen_iff.1 r.1
  obtain ⟨R, hR⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o1 (map_one j ▸ o2.ge N.one_mem)
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_subset_of_mem_nhds₂ (eventually_exists_conjugator_mem_level jc ji kj (N := N) R.toOpenSubgroup (fun d m => o2.le (hR m)) fo)
  refine ⟨C, c1, ⟨U.toOpenSubgroup, fun e m _ => ?_⟩, le⟩
  obtain ⟨d, d1, d2⟩ := hU m
  have kc : ∀ e, Continuous (κ e) := fun e => (continuous_action_uncurry₂ jc ji kj).comp (Continuous.prodMk_right e)
  have kc' : Continuous (κ e).symm := by simpa using kc e⁻¹
  have w := r.2 _ (kc e) u u2
  refine ⟨d, d1, maxCyclic_level_eq_of_mem h r.1 w (fun t => u3 (by simpa using map_mem_pResidual (κ e).symm.toMonoidHom kc' (r.2 _ kc') t))
    (Mx_map_mulAut r c1 _ (ProPGrothendieck.SurfaceActionWeightCriterion.continuous_mulAut_conj₅ d) (ProPGrothendieck.SurfaceActionWeightCriterion.continuous_mulAut_conj₅ d⁻¹ |>.congr (by simp))) (Mx_map_mulAut r c1 _ (kc e) kc') (mem_conjSubgroup_iff₁₂.2 (le ⟨d2 u u1, N.mul_mem (N.mul_mem (N.inv_mem d1) w) d1⟩)) ⟨u, le ⟨u1, u2⟩, rfl⟩⟩
end
end ProPGrothendieck.MarkedSurfaceGroups
