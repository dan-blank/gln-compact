import ForMathlib.Compatibility02.Lemmas

open Cardinal Set

variable {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]

variable (R) in
theorem exists_algebraicIndependent_restrict [IsDomain A] [FaithfulSMul R A] (x : ι → A) :
    ∃ T : Set ι, AlgebraicIndependent R (fun i : T ↦ x i) ∧
      ∀ i, IsAlgebraic (Algebra.adjoin R (range fun i : T ↦ x i)) (x i) := by
  obtain ⟨t, basis⟩ := (AlgebraicIndependent.matroid R A).exists_isBasis (range x) (subset_univ _)
  obtain ⟨independent, subset, algebraic⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 basis
  obtain ⟨T, rfl, injOn⟩ := exists_image_eq_injOn_of_subset_range subset
  rw [forall_mem_range, image_eq_range] at algebraic
  exact ⟨T, (algebraicIndependent_image injOn).2 independent, algebraic⟩

namespace AlgebraicIndependent

variable [IsDomain A] {x : ι → A}

theorem exists_comp_of_isAlgebraic (hx : AlgebraicIndependent R x) {w : κ → A}
    (alg : ∀ i, IsAlgebraic (Algebra.adjoin R (range w)) (x i)) :
    ∃ f : ι → κ, AlgebraicIndependent R (w ∘ f) := by
  have := (faithfulSMul_iff_algebraMap_injective R A).2 hx.algebraMap_injective
  have := (algebraMap R A).domain_nontrivial
  let M := matroid R A
  obtain ⟨t, ht⟩ := M.exists_isBasis (range w) (subset_univ _)
  have indep : M.Indep (range x) := hx.to_subtype_range
  have spanned : range x ⊆ M.closure (range w) := by
    rw [matroid_closure_eq]
    exact range_subset_iff.2 alg
  obtain ⟨e⟩ : Nonempty (range x ↪ t) :=
    indep.cardinalMk_le_isBasis ht.isBasis_closure_right spanned
  let g : ι ↪ t := (Equiv.ofInjective x hx.injective).toEmbedding.trans e
  choose f hf using fun i ↦ ht.subset (g i).2
  exact ⟨f, by simpa [Function.comp_def, hf] using AlgebraicIndependent.comp ht.indep g g.injective⟩

theorem of_isAlgebraic_of_card_le [Finite κ] (hx : AlgebraicIndependent R x) {y : κ → A}
    (alg : ∀ i, IsAlgebraic (Algebra.adjoin R (range y)) (x i)) (card : Nat.card κ ≤ Nat.card ι) :
    AlgebraicIndependent R y := by
  have := (algebraMap R A).domain_nontrivial
  obtain ⟨f, hf⟩ := hx.exists_comp_of_isAlgebraic alg
  have bijective : f.Bijective := hf.injective.of_comp.bijective_of_nat_card_le card
  exact (algebraicIndependent_equiv (.ofBijective f bijective)).1 hf

end AlgebraicIndependent

theorem Algebra.IsAlgebraic.countable (R A : Type*) [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] [Algebra R A] [Module.IsTorsionFree R A] [Countable R] [Algebra.IsAlgebraic R A] :
    Countable A :=
  countable_univ_iff.1 <| (Algebraic.countable R A).mono fun a _ ↦ Algebra.IsAlgebraic.isAlgebraic a

theorem Algebra.trdeg_eq_cardinalMk_of_uncountable (R L : Type*) [CommRing R] [Countable R]
    [Field L] [IsAlgClosed L] [Uncountable L] [Algebra R L] [FaithfulSMul R L] :
    trdeg R L = #L := by
  have := (algebraMap R L).domain_nontrivial
  obtain ⟨s, basis⟩ := exists_isTranscendenceBasis R L
  simpa [basis.cardinalMk_eq_trdeg, eq_comm] using
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ basis mk_le_aleph0
      aleph0_lt_mk
