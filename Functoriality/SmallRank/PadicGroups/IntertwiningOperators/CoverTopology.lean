import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.LiftedRadicals
import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.UnipotentModulus
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {M : Mp n v ψ} {𝔣 : Fam n v} {l l' : 𝔣.Ch} {lam : Fin n → ℤ}
variable [TopologicalSpace M.G] [IsTopologicalGroup M.G] [T2Space M.G]
variable (M) in
def Tp : Prop := IsOpenEmbedding M.s ∧ Continuous M.pr
theorem Tp.nhds (T : Tp M) : 𝓝 (1 : M.G) = map M.s (𝓝 1) := by rw [T.1.map_nhds_eq, map_one]
theorem Tp.basis (T : Tp M) {U : Set M.G} (hU : U ∈ 𝓝 1) : ∃ J : Subgroup M.G, IsOpen (J : Set M.G) ∧
    IsCompact (J : Set M.G) ∧ (J : Set M.G) ⊆ U := by
  rw [T.nhds, mem_map, mem_nhds_iff] at hU
  obtain ⟨W, h1, h2, h3⟩ := hU
  obtain ⟨m, hm⟩ := LA.exists_lev M h2 h3
  refine ⟨((Kvc n v m).subgroupOf M.K').map M.s, T.1.isOpenMap _ ((Kvc_open m).preimage continuous_subtype_val),
    IsCompact.image ?_ T.1.continuous, ?_⟩
  · exact IsInducing.subtypeVal.isCompact_preimage_iff (fun k hk => ⟨⟨k, (hm k hk).1⟩, rfl⟩) |>.2 (Kvc_compact m)
  · rintro _ ⟨k, hk, rfl⟩
    exact h1 (hm k.1 hk).2
theorem Tp.lc (T : Tp M) : LocallyCompactSpace M.G :=
  let ⟨J, a, b, _⟩ := T.basis univ_mem
  b.locallyCompactSpace_of_mem_nhds_of_group (a.mem_nhds J.one_mem)
theorem Tp.cpt (T : Tp M) {C : Set (Sp n (Fv F v))} (hC : IsCompact C) : IsCompact (M.pr ⁻¹' C) := by
  obtain ⟨J, a, b, -⟩ := T.basis univ_mem
  obtain ⟨m, hm⟩ := exists_Kvc (U := M.pr '' J) (by
    have : (M.s ⁻¹' J) ∈ 𝓝 (1 : M.K') := T.1.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_one]; exact a.mem_nhds J.one_mem)
    refine mem_of_superset (M.K'_open.isOpenMap_subtype_val.image_mem_nhds this) ?_
    rintro _ ⟨k, hk, rfl⟩; exact ⟨_, hk, M.projSection k⟩)
  obtain ⟨t, -, h⟩ := cover_cosets (Kvc_open m) hC
  refine (t.isCompact_biUnion fun g _ => (b.image (continuous_const_mul (M.lift g))).union
    (b.image (continuous_const_mul (M.zz * M.lift g)))).of_isClosed_subset (hC.isClosed.preimage T.2) fun x hx => ?_
  obtain ⟨g, hg, e⟩ := h _ hx
  obtain ⟨j, hj, e'⟩ := hm _ e
  refine Set.mem_biUnion hg ?_
  rcases M.eq_or_eq_central_mul_of_proj_eq (x := x) (y := M.lift g * j) (by simp [M.proj_lift₂, e']) with c | c
  · exact .inl ⟨j, hj, c.symm⟩
  · exact .inr ⟨j, hj, by rw [c]; exact mul_assoc _ _ _⟩
end SymplecticTransfer.G4
