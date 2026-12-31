import ForMathlib.ValuedLattice.Basic

open Set Filter Topology

namespace FontaineMazurTheory.ClosedSet

variable {L : Type*} [CompleteMetricLattice L] {s c : Set L} {a : L} (closed : IsClosed s)

include closed

theorem sSup_mem (sub : c ⊆ s) (dir : DirectedOn (· ≤ ·) c) (ne : c.Nonempty) : sSup c ∈ s := by
  have := ne.to_subtype
  have : IsDirectedOrder c := ⟨fun x y => let ⟨z, hz, h⟩ := dir x x.2 y y.2; ⟨⟨z, hz⟩, h⟩⟩
  exact closed.mem_of_tendsto (SupConvergenceClass.tendsto_coe_atTop_isLUB _ c (isLUB_sSup c))
    (.of_forall fun x => sub x.2)

theorem sInf_mem (sub : c ⊆ s) (dir : DirectedOn (· ≥ ·) c) (ne : c.Nonempty) : sInf c ∈ s := by
  have := ne.to_subtype
  have : IsCodirectedOrder c := ⟨fun x y => let ⟨z, hz, h⟩ := dir x x.2 y y.2; ⟨⟨z, hz⟩, h⟩⟩
  exact closed.mem_of_tendsto (InfConvergenceClass.tendsto_coe_atBot_isGLB _ c (isGLB_sInf c))
    (.of_forall fun x => sub x.2)

theorem inf_iInf_mem {κ : Sort*} {x : κ → L} (inf : InfClosed s) (ha : a ∈ s) (h : ∀ i, a ⊓ x i ∈ s) :
    a ⊓ ⨅ i, x i ∈ s := by
  have := sInf_mem closed (c := s ∩ Ici (a ⊓ ⨅ i, x i)) inter_subset_left
    (InfClosed.codirectedOn fun _ p _ q => ⟨inf p.1 q.1, le_inf p.2 q.2⟩) ⟨a, ha, inf_le_left⟩
  convert this using 1
  exact le_antisymm (le_sInf fun _ p => p.2) (le_inf (sInf_le ⟨ha, inf_le_left⟩)
    (le_iInf fun i => sInf_le_of_le ⟨h i, inf_le_inf_left a (iInf_le x i)⟩ inf_le_right))

theorem exists_minimal (ha : a ∈ s) : ∃ m ≤ a, Minimal (· ∈ s) m := by
  have bound (c : Set L) (sub : c ⊆ s) (chain : IsChain (· ≥ ·) c) (y) (hy : y ∈ c) : ∃ m ∈ s, ∀ z ∈ c, m ≤ z :=
    ⟨sInf c, sInf_mem closed sub chain.directedOn ⟨y, hy⟩, fun _ => sInf_le⟩
  exact zorn_le_nonempty₀ (α := Lᵒᵈ) s bound a ha

end FontaineMazurTheory.ClosedSet
