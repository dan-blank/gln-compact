import ForMathlib.Compatibility02.Lemmas

namespace Subgroup

variable {G X : Type*} [Group G] {H K : Subgroup G}

@[to_additive]
theorem relIndex_mem_Icc_of_fibers [Finite X] (f : K → X)
    (mem : ∀ a b : K, f a = f b → (b : G)⁻¹ * a ∈ H) : H.relIndex K ∈ Set.Icc 1 (Nat.card X) := by
  have injective : Function.Injective fun q : K ⧸ H.subgroupOf K ↦ f q.out := fun p q eq ↦ by
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (mem _ _ eq.symm)
  have := Finite.of_injective _ injective
  exact ⟨Nat.card_pos, Nat.card_le_card_of_injective _ injective⟩

@[to_additive]
theorem relIndex_mem_Icc_trans {L : Subgroup G} {a b : ℕ}
    (inner : H.relIndex K ∈ Set.Icc 1 a) (outer : K.relIndex L ∈ Set.Icc 1 b) :
    H.relIndex L ∈ Set.Icc 1 (a * b) := by
  have ne : H.relIndex K ≠ 0 := Nat.one_le_iff_ne_zero.1 inner.1
  have ne' : K.relIndex L ≠ 0 := Nat.one_le_iff_ne_zero.1 outer.1
  have finite := relIndex_ne_zero_trans ne ne'
  refine ⟨Nat.pos_of_ne_zero finite, ?_⟩
  grw [relIndex_le_of_le_left (inf_le_left (b := K)) (relIndex_inf_ne_zero finite ne'),
    ← relIndex_inf_mul_relIndex, relIndex_le_of_le_right inf_le_left ne, inner.2, outer.2]

end Subgroup
