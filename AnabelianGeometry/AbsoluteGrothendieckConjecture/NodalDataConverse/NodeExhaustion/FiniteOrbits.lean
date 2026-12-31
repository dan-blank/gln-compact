import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodeExhaustion.UniqueVertexGroupKey

namespace AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}

omit [TotallyDisconnectedSpace E] in
theorem conjCyclic_flag_conjNormal (hπ : Continuous π) (hE : E1 G = ⊤) (γ : E) (b : GraphFlag k n) :
    ConjCyc (G.y b) (MulAut.conjNormal γ (G.y b)) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have h0 : γ ∈ E1 G := hE ▸ Subgroup.mem_top γ
  have h1 := Subgroup.mem_iInf.1 h0 b
  rw [sup_comm, Subgroup.mem_sup_of_normal_left] at h1
  obtain ⟨f, hf, m, hm, rfl⟩ := h1
  refine ⟨⟨f, hf⟩, ?_⟩
  rw [← cyc_conj_eq_cyc_conj ⟨f, hf⟩ ((as_NE_cyc _ _).1 hm.2)]
  congr 1
  apply Subtype.ext
  simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  group

omit [TotallyDisconnectedSpace E] in
theorem fg_conj (hπ : Continuous π) (hE : E1 G = ⊤) (γ : E) {z : π.ker} (h : memConjFlagGroup G z) :
    memConjFlagGroup G (MulAut.conjNormal γ z) := by
  obtain ⟨b, t, ht⟩ := h
  obtain ⟨s, hs⟩ := conjCyclic_flag_conjNormal hπ hE γ b
  have h1 := grp_map_mem ((MulAut.conjNormal γ : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π γ) ht
  simp only [MonoidHom.coe_coe, map_mul, map_inv] at h1
  rw [cyc_conj_eq_cyc_conj _ hs] at h1
  refine ⟨b, MulAut.conjNormal γ t * s, ?_⟩
  convert h1 using 2
  group

omit [TotallyDisconnectedSpace E] in
theorem finiteOrbit_of_conjCyclic_edge (hπ : Continuous π) (hE : E1 G = ⊤) {z : π.ker} {e : Fin k} (h : ConjCyc (G.c e) z) :
    HasFiniteConjClassOrbit π z := by
  refine ⟨{G.c e}, fun γ c' hc' => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
  have e1 : c' = MulAut.conjNormal γ z := Subtype.ext hc'
  rw [e1]
  exact conjCyc_trans (conjCyclic_flag_conjNormal hπ hE γ _)
    (conjCyc_map ((MulAut.conjNormal γ : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π γ) h)

end
end AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion
