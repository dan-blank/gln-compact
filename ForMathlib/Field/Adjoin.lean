import ForMathlib.Field.Automorphism.Galois

open IntermediateField Set

instance IntermediateField.isScalarTower_of_isScalarTower {k E L : Type*} [Field k] [Field E]
    [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    (C : IntermediateField E L) : IsScalarTower k C L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

section Generators

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k) in
theorem IntermediateField.adjoin_preimage_val_eq_top (S : Set K) :
    adjoin k (Subtype.val ⁻¹' S : Set (adjoin k S)) = ⊤ := by
  apply lift_injective
  rw [lift_adjoin, lift_top, image_preimage_eq_of_subset (by simp)]

variable (k) in
theorem IntermediateField.adjoin_range_coord_eq_top {τ : Type*} (x : τ → K) :
    adjoin k (range fun i ↦
      (⟨x i, subset_adjoin k _ (mem_range_self i)⟩ : adjoin k (range x))) = ⊤ := by
  apply lift_injective
  rw [lift_adjoin, lift_top, ← range_comp]
  rfl

theorem IntermediateField.map_mem_of_adjoin_eq_top {L : Type*} [Field L] {s : Set K}
    (top : adjoin k s = ⊤) (f : K →+* L) {S : Subfield L}
    (constants : ∀ c, f (algebraMap k K c) ∈ S) (generators : ∀ a ∈ s, f a ∈ S) (a : K) : f a ∈ S :=
  adjoin_le_subfield k s (K := S.comap f) (range_subset_iff.mpr constants) generators
    (top.ge mem_top)

theorem IntermediateField.adjoin_simple_inv (f : K) : k⟮f⁻¹⟯ = k⟮f⟯ :=
  eq_of_forall_ge_iff fun F ↦ by simp only [adjoin_simple_le_iff, inv_mem_iff]

theorem IntermediateField.finrank_iSup_le_prod {ι : Type*} [Fintype ι]
    (F : ι → IntermediateField k K) :
    Module.finrank k ↥(⨆ i, F i) ≤ ∏ i, Module.finrank k (F i) := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact IntermediateField.finrank_bot.le
  | insert i s hi ih => grw [Finset.sup_insert, Finset.prod_insert hi, finrank_sup_le, ih]

section FractionRing

variable {S : Set K}

theorem AlgHom.isFractionRing_of_adjoin_eq_top {O A : Type*} [CommRing O] [CommRing A]
    [Algebra O A] [Algebra O k] [IsFractionRing O k] [Algebra O K] [IsScalarTower O k K]
    (f : A →ₐ[O] K) (hf : Function.Injective f) (top : adjoin k S = ⊤) (subset : S ⊆ Set.range f) :
    letI := f.toAlgebra
    IsFractionRing A K := by
  let := f.toAlgebra
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2 hf
  let E := Subfield.closure (f.toRingHom.range : Set K)
  have base (a : O) : algebraMap O K a ∈ E := Subfield.subset_closure ⟨_, f.commutes a⟩
  have constants (c : k) : algebraMap k K c ∈ E := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := O) c
    simpa [← IsScalarTower.algebraMap_apply] using div_mem (base a) (base b)
  refine .of_field A K fun z ↦ ?_
  have mem : z ∈ E :=
    map_mem_of_adjoin_eq_top top (.id K) constants (subset.trans Subfield.subset_closure) z
  rw [Subfield.mem_closure_iff, Subring.closure_eq] at mem
  obtain ⟨_, ⟨r, rfl⟩, _, ⟨s, rfl⟩, rfl⟩ := mem
  exact ⟨r, s, rfl⟩

variable (k) in
theorem Algebra.finiteType_integralClosure_adjoin {O : Type*} [CommRing O] [IsNoetherianRing O]
    [Algebra O k] [IsFractionRing O k] [Algebra O K] [IsScalarTower O k K] [Finite S]
    [IsIntegrallyClosed (adjoin O S)] [FiniteDimensional (IntermediateField.adjoin k S) K]
    [Algebra.IsSeparable (IntermediateField.adjoin k S) K] :
    FiniteType O (integralClosure (adjoin O S) K) := by
  let A := adjoin O S
  let E := IntermediateField.adjoin k S
  let f : A →ₐ[O] E := Subalgebra.inclusion (T := E.toSubalgebra.restrictScalars O)
    (adjoin_le (IntermediateField.subset_adjoin k S))
  algebraize [f.toRingHom]
  have : IsFractionRing A E := f.isFractionRing_of_adjoin_eq_top (Subalgebra.inclusion_injective _)
    (adjoin_preimage_val_eq_top k S) fun a ha ↦ ⟨⟨a, subset_adjoin ha⟩, rfl⟩
  have : IsScalarTower A E K := .of_algebraMap_eq' rfl
  have : FiniteType O A := .adjoin_of_finite S.toFinite
  have := FiniteType.isNoetherianRing O A
  have := IsScalarTower.subalgebra' A K K (integralClosure A K)
  have finite : Module.Finite A (integralClosure A K) := IsIntegralClosure.finite A E K _
  exact .trans (S := A) ‹_› finite.finiteType

variable {A L : Type*} [CommRing A] [Algebra k A] [Field L] [Algebra k L]

end FractionRing

end Generators

section Domain

variable {R F A B : Type*} [CommRing R] [CommRing F] [IsDomain F] [CommRing A] [CommRing B]
  [IsDomain B] [Algebra R A] {a : A} {Y : Set A}

theorem IsAlgebraic.map_of_isAlgebraic_adjoin [Algebra F B]
    (ha : IsAlgebraic (Algebra.adjoin R Y) a) {j : A →+* B} (injective : Function.Injective j)
    (hR : ∀ r : R, IsAlgebraic F (j (algebraMap R A r))) (hY : ∀ y ∈ Y, IsAlgebraic F (j y)) :
    IsAlgebraic F (j a) := by
  let E := Subalgebra.algebraicClosure F B
  have le : (Algebra.adjoin R Y).toSubring ≤ E.toSubring.comap j := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    exact union_subset (range_subset_iff.2 hR) hY
  let φ : Algebra.adjoin R Y →+* E := j.restrict _ _ le
  have over_E : IsAlgebraic E (j a) :=
    ha.ringHom_of_comp_eq φ j (fun _ _ eq ↦ Subtype.ext (injective congr($eq))) rfl
  exact over_E.restrictScalars F

theorem IsAlgebraic.of_isAlgebraic_adjoin [IsDomain A] [Algebra F A]
    (ha : IsAlgebraic (Algebra.adjoin R Y) a) (hR : ∀ r : R, IsAlgebraic F (algebraMap R A r))
    (hY : ∀ y ∈ Y, IsAlgebraic F y) : IsAlgebraic F a :=
  ha.map_of_isAlgebraic_adjoin (j := .id A) Function.injective_id hR hY

end Domain

section Field

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {s : Set K} {a : K}

theorem IsAlgebraic.of_intermediateField_adjoin {E : Type*} [Field E] [Algebra k E] [Algebra E K]
    [IsScalarTower k E K] (ha : IsAlgebraic (adjoin k s) a) (hs : ∀ b ∈ s, IsAlgebraic E b) :
    IsAlgebraic E a :=
  (isAlgebraic_adjoin_iff.1 ha).of_isAlgebraic_adjoin
    (fun c ↦ (isAlgebraic_algebraMap c).tower_top E)
    hs

end Field
