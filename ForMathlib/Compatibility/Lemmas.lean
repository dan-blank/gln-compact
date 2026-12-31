module

public import Mathlib
public import ForMathlib.Compatibility.ShortNames

public section

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.overlappingInstances false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

instance CompatibilityTheory.TrivSqZeroExt.isScalarTower_self {S R M : Type*} [Mul R] [AddZeroClass M]
    [SMul R M] [SMul Rᵐᵒᵖ M] [SMul S R] [DistribSMul S M] [IsScalarTower S R R]
    [IsScalarTower S R M] [SMulCommClass S Rᵐᵒᵖ M] :
    IsScalarTower S (TrivSqZeroExt R M) (TrivSqZeroExt R M) where
  smul_assoc s x y := TrivSqZeroExt.ext (smul_assoc s x.fst y.fst) <| by
    change (s • x.fst) • y.snd + MulOpposite.op y.fst • s • x.snd =
      s • (x.fst • y.snd + MulOpposite.op y.fst • x.snd)
    rw [smul_add, smul_assoc, smul_comm s (MulOpposite.op y.fst)]

instance CompatibilityTheory.TrivSqZeroExt.smulCommClass_self {S R M : Type*} [Mul R] [AddZeroClass M]
    [SMul R M] [SMul Rᵐᵒᵖ M] [SMul S R] [DistribSMul S M] [SMulCommClass R S R]
    [SMulCommClass R S M] [IsScalarTower S Rᵐᵒᵖ M] :
    SMulCommClass (TrivSqZeroExt R M) S (TrivSqZeroExt R M) where
  smul_comm x s y := TrivSqZeroExt.ext (smul_comm x.fst s y.fst) <| by
    change x.fst • s • y.snd + MulOpposite.op (s • y.fst) • x.snd =
      s • (x.fst • y.snd + MulOpposite.op y.fst • x.snd)
    rw [smul_add, smul_comm x.fst s, MulOpposite.op_smul, smul_assoc]

@[expose, reducible] noncomputable def CompatibilityTheory.MeasureTheory.ProbabilityMeasure.map
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : MeasureTheory.ProbabilityMeasure Ω) {f : Ω → Ω'}
    (f_aemble : AEMeasurable f (ν : MeasureTheory.Measure Ω)) :
    MeasureTheory.ProbabilityMeasure Ω' :=
  _root_.MeasureTheory.ProbabilityMeasure.map ν f

protected theorem CompatibilityTheory.MeasurableSet.cond.{u_1} {α : Type u_1} {m : MeasurableSpace α} {s₁ s₂ : Set α} (h₁ : MeasurableSet s₁) (h₂ : MeasurableSet s₂) {i : Bool} : MeasurableSet (bif i then s₁ else s₂) := by
  intros; simp_all [_root_.MeasurableSet.cond]

theorem CompatibilityTheory.CompleteSublattice.subtype_apply.{u_1} {α : Type u_1} [CompleteLattice α] (L : Sublattice α) (a : ↥L) : (Sublattice.subtype L : ↥L → α) a = (↑a : α) := by
  intros; simp

theorem CompatibilityTheory.Module.Basis.repr_reindex.{u_1, u_2, u_3, u_6} {ι : Type u_1} {ι' : Type u_2} {R : Type u_3} {M : Type u_6} [Semiring R] [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) (x : M) (e : ι ≃ ι') : (Module.Basis.repr (Module.Basis.reindex b e) : M → ι' →₀ R) x = Finsupp.mapDomain (⇑e : ι → ι') ((Module.Basis.repr b : M → ι →₀ R) x) := by
  intros; ext; simp_all

theorem CompatibilityTheory.MeromorphicOn.fun_sum.{u_1, u_3, u_5} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_3} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {U : Set 𝕜} {ι : Type u_5} {s : Finset ι} {f : ι → 𝕜 → E} (h : ∀ (σ : ι), MeromorphicOn (f σ) U) : MeromorphicOn (fun (z : 𝕜) => ∑ n ∈ s, f n z) U := by
  intros; apply _root_.MeromorphicOn.fun_sum <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.IsCompact.elim_finite_subfamily_closed.{u, v} {X : Type u} [TopologicalSpace X] {s : Set X} {ι : Type v} (hs : IsCompact s) (t : ι → Set X) (htc : ∀ (i : ι), IsClosed (t i)) (hst : s ∩ ⋂ (i : ι), t i = ∅) : ∃ (u : Finset ι), s ∩ ⋂ i ∈ u, t i = ∅ := by
  simpa only [Set.disjoint_iff_inter_eq_empty] using _root_.IsCompact.elim_finite_subfamily_closed hs t htc (Set.disjoint_iff_inter_eq_empty.2 hst)

theorem CompatibilityTheory.IsCompact.elim_directed_family_closed.{u, v} {X : Type u} [TopologicalSpace X] {s : Set X} {ι : Type v} [Nonempty ι] (hs : IsCompact s) (t : ι → Set X) (htc : ∀ (i : ι), IsClosed (t i)) (hst : s ∩ ⋂ (i : ι), t i = ∅) (hdt : Directed (fun (x1 x2 : Set X) => x1 ⊇ x2) t) : ∃ (i : ι), s ∩ t i = ∅ := by
  simpa only [Set.disjoint_iff_inter_eq_empty] using _root_.IsCompact.elim_directed_family_closed hs t htc (Set.disjoint_iff_inter_eq_empty.2 hst) hdt

theorem CompatibilityTheory.exists_subset_nhds_of_isCompact.{u_1, u_4} {X : Type u_1} [TopologicalSpace X] [T2Space X] {ι : Type u_4} [Nonempty ι] {V : ι → Set X} (hV : Directed (fun (x1 x2 : Set X) => x1 ⊇ x2) V) (hV_cpct : ∀ (i : ι), IsCompact (V i)) {U : Set X} (hU : ∀ x ∈ ⋂ (i : ι), V i, U ∈ nhds x) : ∃ (i : ι), V i ⊆ U := by
  exact _root_.exists_subset_nhds_of_isCompact hV hV_cpct (mem_nhdsSet_iff_forall.2 hU)

theorem CompatibilityTheory.exists_subset_nhds_of_isCompact'.{u, u_1} {X : Type u} {ι : Type u_1} [TopologicalSpace X] [Nonempty ι] {V : ι → Set X} (hV : Directed (fun (x1 x2 : Set X) => x1 ⊇ x2) V) (hV_cpct : ∀ (i : ι), IsCompact (V i)) (hV_closed : ∀ (i : ι), IsClosed (V i)) {U : Set X} (hU : ∀ x ∈ ⋂ (i : ι), V i, U ∈ nhds x) : ∃ (i : ι), V i ⊆ U := by
  exact _root_.exists_subset_nhds_of_isCompact' hV hV_cpct hV_closed (mem_nhdsSet_iff_forall.2 hU)

theorem CompatibilityTheory.exists_subset_nhds_of_compactSpace.{u, u_1} {X : Type u} {ι : Type u_1} [TopologicalSpace X] [CompactSpace X] [Nonempty ι] {V : ι → Set X} (hV : Directed (fun (x1 x2 : Set X) => x1 ⊇ x2) V) (hV_closed : ∀ (i : ι), IsClosed (V i)) {U : Set X} (hU : ∀ x ∈ ⋂ (i : ι), V i, U ∈ nhds x) : ∃ (i : ι), V i ⊆ U := by
  exact _root_.exists_subset_nhds_of_compactSpace hV hV_closed (mem_nhdsSet_iff_forall.2 hU)

theorem CompatibilityTheory.MeasureTheory.MemLp.mul.{u_1, u_2} {α : Type u_1} {x__ : MeasurableSpace α} {𝕜 : Type u_2} [NormedRing 𝕜] {μ : MeasureTheory.Measure α} {p q r : ENNReal} {f φ : α → 𝕜} (hf : MeasureTheory.MemLp f q μ) (hφ : MeasureTheory.MemLp φ p μ) [hpqr : ENNReal.HolderTriple p q r] : MeasureTheory.MemLp (φ * f) r μ := by
  exact _root_.MeasureTheory.MemLp.mul hφ hf

theorem CompatibilityTheory.MeasureTheory.MemLp.mul'.{u_1, u_2} {α : Type u_1} {x__ : MeasurableSpace α} {𝕜 : Type u_2} [NormedRing 𝕜] {μ : MeasureTheory.Measure α} {p q r : ENNReal} {f φ : α → 𝕜} (hf : MeasureTheory.MemLp f q μ) (hφ : MeasureTheory.MemLp φ p μ) [hpqr : ENNReal.HolderTriple p q r] : MeasureTheory.MemLp (fun (x : α) => φ x * f x) r μ := by
  exact _root_.MeasureTheory.MemLp.mul hφ hf

theorem CompatibilityTheory.MeasureTheory.MemLp.smul.{u_1, u_2, u_3} {𝕜 : Type u_1} {α : Type u_2} {E : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedRing 𝕜] [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E] {p q r : ENNReal} {f : α → E} {φ : α → 𝕜} (hf : MeasureTheory.MemLp f q μ) (hφ : MeasureTheory.MemLp φ p μ) [hpqr : ENNReal.HolderTriple p q r] : MeasureTheory.MemLp (φ • f) r μ := by
  exact _root_.MeasureTheory.MemLp.smul hφ hf

theorem CompatibilityTheory.JoinedIn.map.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [TopologicalSpace X] [TopologicalSpace Y] {x y : X} {F : Set X} (h : JoinedIn F x y) {f : X → Y} (hf : Continuous f) : JoinedIn (f '' F) (f x) (f y) := by
  exact _root_.JoinedIn.map h hf.continuousOn

theorem CompatibilityTheory.Function.Injective.encard_range.{u_1, u_2} {α : Type u_1} {β : Type u_2} {f : α → β} (hf : Function.Injective f) : ENat.card α ≤ Set.encard (Set.range f) := by
  exact (_root_.Function.Injective.encard_range hf).ge

theorem CompatibilityTheory.List.tfae_cons_of_mem {a b : Prop} {l : List Prop} (h : b ∈ l) : List.TFAE (a :: l) ↔ (a ↔ b) ∧ List.TFAE l := by
  exact List.tfae_cons h

theorem CompatibilityTheory.Algebra.isMulCommutative_adjoin.{uR, uA} (R : Type uR) {A : Type uA} [CommSemiring R] [Semiring A] [Algebra R A] {s : Set A} (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) : IsMulCommutative ↥(Algebra.adjoin R s) := by
  exact _root_.Algebra.isMulCommutative_adjoin R (fun x hx y hy _ => hcomm x hx y hy)

theorem CompatibilityTheory.infinite_zpowers.{u_3} {α : Type u_3} [Group α] {a : α} : Set.Infinite (↑(Subgroup.zpowers a) : Set α) ↔ ¬IsOfFinOrder a := by
  exact Set.infinite_coe_iff.symm.trans _root_.infinite_zpowers

theorem CompatibilityTheory.infinite_zmultiples.{u_3} {α : Type u_3} [AddGroup α] {a : α} : Set.Infinite (↑(AddSubgroup.zmultiples a) : Set α) ↔ ¬IsOfFinAddOrder a := by
  exact Set.infinite_coe_iff.symm.trans _root_.infinite_zmultiples

theorem CompatibilityTheory.Subring.isMulCommutative_closure.{u_1} {R : Type u_1} [Ring R] {s : Set R} (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) : IsMulCommutative ↥(Subring.closure s) := by
  exact _root_.Subring.isMulCommutative_closure  (fun x hx y hy _ => hcomm x hx y hy)

instance (priority := 50) CompatibilityTheory.isWellFounded_of_wellFounded {α : Type*} (r : α → α → Prop)
    [h : WellFounded r] : IsWellFounded α r := ⟨h⟩

instance (priority := 50) CompatibilityTheory.wellFounded_of_isWellFounded {α : Type*} (r : α → α → Prop)
    [h : IsWellFounded α r] : WellFounded r := h.wf

attribute [bound] mul_le_one₀

attribute [norm_cast] CompatibilityTheory.MvPolynomial.coeff_coe

attribute [simp]
  CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalence_inverse
  CompatibilityTheory.DirectSum.decompose_bracket
  CompatibilityTheory.infinite_zpowers
  Equiv.finsetCongr_trans
  Filter.bliminf_or_le_inf_aux_right
  Filter.bliminf_sup_le_or_aux_left
  Isometry.extensionHom_coe
  LowerAdjoint.closure_le_closed_iff_le
  SSet.yonedaEquiv_symm_comp
  SkewMonoidAlgebra.sum_add
  CategoryTheory.CategoryOfElements.costructuredArrowULiftYonedaEquivalence_inverse_obj
  CategoryTheory.CategoryOfElements.map_π
  Filter.bliminf_sup_le_and_aux_left
  Filter.bliminf_sup_le_or_aux_right
  SSet.Subcomplex.yonedaEquiv_toOfSimplex
  SkewMonoidAlgebra.sum_ite_eq'
  StarAlgEquiv.toStarRingEquiv_eq_coe
  CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalenceInverseπ_hom_app
  Filter.bliminf_sup_le_and_aux_right
  SkewMonoidAlgebra.sum_single_index
  TensorProduct.dualDistribInvOfBasis_apply
  CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalenceInverseπ_inv_app
  CategoryTheory.CategoryOfElements.structuredArrowEquivalence_functor
  Filter.bliminf_sup_le_inf_aux_left
  Fin.coe_of_injective_castLE_symm
  SkewMonoidAlgebra.sum_zero
  Subgroup.Commensurable.commensurator'_mem_iff
  modelWithCornersEuclideanHalfSpace_toFun
  CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalence_functor
  CategoryTheory.CategoryOfElements.structuredArrowEquivalence_inverse
  CategoryTheory.Limits.colimit.pre_desc_assoc
  CompatibilityTheory.infinite_zmultiples
  Equiv.finsetCongr_symm
  Filter.bliminf_or_le_inf_aux_left
  Filter.bliminf_sup_le_inf_aux_right
  Fin.coe_of_injective_castSucc_symm
  SkewMonoidAlgebra.sum_zero_index

attribute [simp 1100] CompatibilityTheory.Module.Basis.repr_reindex

end
