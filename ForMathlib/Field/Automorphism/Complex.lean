import ForMathlib.Field.Embedding
import ForMathlib.Field.Transcendence.AlgebraicIndependent

open Cardinal

theorem Algebra.EssFiniteType.countable (k L : Type) [Field k] [Field L] [Algebra k L]
    [Countable k] [Algebra.EssFiniteType k L] : Countable L := by
  obtain ⟨s, top⟩ := IntermediateField.fg_top k L
  have card_le : #(IntermediateField.adjoin k (s : Set L)) ≤ ℵ₀ :=
    (IntermediateField.cardinalMk_adjoin_le k _).trans (by simp)
  rwa [top, IntermediateField.topEquiv.cardinal_eq, mk_le_aleph0_iff] at card_le

instance Algebra.IsAlgebraic.countable_of_rat (K : Type*) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] : Countable K :=
  Algebra.IsAlgebraic.countable ℚ K

namespace Complex

instance uncountable : Uncountable ℂ := ofReal_injective.uncountable

theorem exists_ringEquiv_apply_eq {K : Type*} [Field K] [Countable K] (ι ι' : K →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x :=
  IsAlgClosed.exists_ringEquiv_apply_eq_of_ker_eq rfl (Ideal.ext (by simp))

variable {k : Type*} [Field k] [Algebra k ℂ] {z : ℂ}

theorem isAlgebraic_of_countable_conjugates {C : Set ℂ} (countable : C.Countable)
    (conjugates : ∀ σ : Gal(ℂ/k), σ z ∈ C) : IsAlgebraic k z := by
  by_contra hz
  have cover : Set.univ ⊆ C ∪ (z + ·) ⁻¹' C := fun w _ ↦ by
    by_cases hw : IsAlgebraic k w
    · obtain ⟨σ, moves : σ z = z + w⟩ := Transcendental.exists_algEquiv_apply_eq_add hz hw
      exact .inr (by simpa [moves] using conjugates σ)
    · obtain ⟨σ, moves : σ z = w⟩ := Transcendental.exists_algEquiv_apply_eq hz hw
      exact .inl (by simpa [moves] using conjugates σ)
  have translate : ((z + ·) ⁻¹' C).Countable := countable.preimage (add_right_injective z)
  exact not_countable_complex ((countable.union translate).mono cover)

theorem mem_range_algebraMap_of_forall_algEquiv (hz : ∀ σ : ℂ ≃ₐ[k] ℂ, σ z = z) :
    z ∈ Set.range (algebraMap k ℂ) := by
  have : CharZero k := (algebraMap k ℂ).charZero
  exact IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv hz

instance instIsInvariantAlgEquiv : Algebra.IsInvariant k ℂ Gal(ℂ/k) := ⟨fun _ ↦ mem_range_algebraMap_of_forall_algEquiv⟩

theorem mem_range_of_forall_ringEquiv_eq {K : Type*} [Field K] (ι : K →+* ℂ) {z : ℂ}
    (hz : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ z = z) : z ∈ ι.range :=
  let := ι.toAlgebra
  mem_range_algebraMap_of_forall_algEquiv (k := K) fun σ ↦ hz σ σ.commutes

instance instIsInvariantRatRingEquiv : Algebra.IsInvariant ℚ ℂ (ℂ ≃+* ℂ) :=
  ⟨fun _ fixed ↦ mem_range_of_forall_ringEquiv_eq (algebraMap ℚ ℂ) fun σ _ ↦ fixed σ⟩

variable (k) in
theorem index_range_toRingAut [CharZero k] :
    (MulSemiringAction.toRingAut Gal(ℂ/k) ℂ).range.index = Module.finrank ℚ k := by
  let e := (algebraMap k ℂ).toRatAlgHom
  rw [e.equivFieldRange.toLinearEquiv.finrank_eq,
    e.fieldRange.finrank_eq_index_fixingSubgroup (ℂ ≃+* ℂ)]
  refine congrArg _ (le_antisymm ?_ fun σ fixes ↦ ⟨.ofRingEquiv fun a ↦ fixes ⟨_, a, rfl⟩, rfl⟩)
  rintro _ ⟨g, rfl⟩ ⟨_, a, rfl⟩
  exact g.commutes a

instance finiteIndex_range_toRingAut [NumberField k] :
    (MulSemiringAction.toRingAut Gal(ℂ/k) ℂ).range.FiniteIndex :=
  ⟨(index_range_toRingAut k).trans_ne Module.finrank_pos.ne'⟩

end Complex
