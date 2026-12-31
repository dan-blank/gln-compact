import ForMathlib.Field.Transcendence.Basis

open IntermediateField Module Set
open Submodule (span)
open scoped TensorProduct

theorem LinearIndependent.exists_linearMap {k ι V W : Type*} [Field k] [AddCommGroup V]
    [AddCommGroup W] [Module k V] [Module k W] {v : ι → V} (hv : LinearIndependent k v)
    (w : ι → W) : ∃ L : V →ₗ[k] W, ∀ i, L (v i) = w i := by
  obtain ⟨π, retracts⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hv)
  refine ⟨Finsupp.linearCombination k w ∘ₗ π, fun i ↦ ?_⟩
  simpa using congr(Finsupp.linearCombination k w ($retracts (.single i 1)))

namespace Submodule

variable {K A C M : Type*} [Field K] [Field A] [CommRing C] [Field M] [Algebra K A] [Algebra K M]
  [Algebra A M] [IsScalarTower K A M] [Algebra C M] {x : M}

omit [Algebra K A] [Algebra K M] [IsScalarTower K A M] in
theorem smul_algebraMap_comm (t : C) (a : A) : t • algebraMap A M a = a • algebraMap C M t := by
  simp only [Algebra.smul_def, mul_comm]

omit [Algebra K M] [IsScalarTower K A M] in
theorem apply_mem_span_of_forall_mem_one {ρ : Dual A M}
    (values : ∀ t : C, ρ (algebraMap C M t) ∈ (1 : Submodule K A)) (S : Set A) (y : M)
    (hy : y ∈ span C (algebraMap A M '' S)) : ρ y ∈ span K S := by
  obtain ⟨_, subset, t, rfl⟩ := (mem_span_image_iff_exists_fun _).1 hy
  rw [map_sum]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [smul_algebraMap_comm, map_smul, ← mul_one (span K S)]
  exact mul_mem_mul (subset_span (subset a.2)) (values (t a))

variable (disjoint : ∀ s : Set C,
  LinearIndepOn K (algebraMap C M) s → LinearIndepOn A (algebraMap C M) s)
include disjoint

theorem exists_sum_smul_coefficient_eq (T : Set C) {S₀ : Set A}
    (hx : x ∈ span C (algebraMap A M '' S₀)) :
    ∃ (s : Finset C) (ρ : C → Dual A M), ∑ u ∈ s, u • algebraMap A M (ρ u x) = x ∧
      (∀ u ∉ T, ∀ t ∈ T, ρ u (algebraMap C M t) = 0) ∧
        ∀ u S, ∀ y ∈ span C (algebraMap A M '' S), ρ u y ∈ span K S := by
  classical
  obtain ⟨b₀, subset₀, -, spans₀, independent₀⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K (algebraMap C M)) T.empty_subset
  obtain ⟨b, -, le, spans, independent⟩ :=
    exists_linearIndepOn_extension independent₀ b₀.subset_univ
  obtain ⟨g, basis⟩ : ∃ g : M →ₗ[A] C →₀ A, ∀ t ∈ b, g (algebraMap C M t) = .single t 1 :=
    ((disjoint b independent).exists_linearMap (.single ·.1 1)).imp fun _ eq t ht ↦ eq ⟨t, ht⟩
  let ρ (u : C) : Dual A M := Finsupp.lapply u ∘ₗ g
  refine ⟨(g x).support, ρ, ?_, fun u outside ↦ ?_, fun u ↦ ?_⟩
  ·
    have mem : x ∈ span A (algebraMap C M '' b) := by
      obtain ⟨_, -, t, rfl⟩ := (mem_span_image_iff_exists_fun _).1 hx
      simp only [smul_algebraMap_comm]
      exact sum_mem fun a _ ↦ smul_mem _ _ (span_subset_span K A _ (spans ⟨_, trivial, rfl⟩))
    simp only [smul_algebraMap_comm]
    exact LinearMap.eqOn_span (f := Finsupp.linearCombination A (algebraMap C M) ∘ₗ g) (g := .id)
      (forall_mem_image.2 fun t ht ↦ by simp [basis t ht]) mem
  ·
    have zero (t) (ht : t ∈ b₀) : ρ u (algebraMap C M t) = 0 := by
      simp [ρ, basis t (le ht), ne_of_mem_of_not_mem (subset₀ ht) outside]
    have kills : span K (algebraMap C M '' b₀) ≤ ((ρ u).restrictScalars K).ker :=
      span_le.2 (image_subset_iff.2 zero)
    exact fun t ht ↦ kills (spans₀ ⟨t, ht, rfl⟩)
  ·
    have rational (t) (ht : t ∈ b) : ρ u (algebraMap C M t) ∈ (1 : Submodule K A) := by
      simp [ρ, basis t ht, Finsupp.single_apply, ite_mem, one_le.1, -Submodule.mem_one]
    have values : span K (algebraMap C M '' b) ≤ comap ((ρ u).restrictScalars K) 1 :=
      span_le.2 (image_subset_iff.2 rational)
    exact apply_mem_span_of_forall_mem_one fun t ↦ values (spans ⟨t, trivial, rfl⟩)

theorem exists_dual_apply_ne_zero {T : Set C} {S₀ : Set A} (hx : x ∈ span C (algebraMap A M '' S₀))
    (notMem : x ∉ span A (algebraMap C M '' T)) :
    ∃ ρ : Dual A M, ρ x ≠ 0 ∧ (∀ t ∈ T, ρ (algebraMap C M t) = 0) ∧
      ∀ S, ∀ y ∈ span C (algebraMap A M '' S), ρ y ∈ span K S := by
  obtain ⟨s, ρ, sum, adapted, values⟩ := exists_sum_smul_coefficient_eq disjoint T hx
  obtain ⟨u, term⟩ : ∃ u, ρ u x • algebraMap C M u ∉ span A (algebraMap C M '' T) := by
    simp only [smul_algebraMap_comm] at sum
    exact not_forall.1 fun mem ↦ notMem (mem_of_eq_of_mem sum.symm (sum_mem fun u _ ↦ mem u))
  exact ⟨ρ u, fun zero ↦ term (by simp [zero]),
    adapted u fun mem ↦ term (smul_mem _ _ (subset_span ⟨u, mem, rfl⟩)), values u⟩

theorem mem_span_of_algebraMap_mem {S : Set A} {a : A}
    (ha : algebraMap A M a ∈ span C (algebraMap A M '' S)) : a ∈ span K S := by
  have one_mem : (1 : M) ∈ span C (algebraMap A M '' {1}) := by simp
  obtain ⟨ρ, ne, -, values⟩ := exists_dual_apply_ne_zero disjoint (T := ∅) one_mem (by simp)
  obtain ⟨b, hb : b • 1 = ρ 1⟩ := mem_span_singleton.1 (values {1} 1 one_mem)
  have b_ne : b ≠ 0 := fun zero ↦ ne (by simp [← hb, zero])
  have value : ρ (algebraMap A M a) = b • a := by simp [Algebra.algebraMap_eq_smul_one, ← hb]
  exact (smul_mem_iff _ b_ne).1 (value ▸ values S _ ha)

end Submodule

namespace Field

variable {k F K L F' L' : Type*} [Field k] [Field F] [Field K] [Field L] [Field F'] [Field L']

structure IsDisjointCompositum (a : k →+* F) (b : k →+* K) (c : F →+* L) (φ : K →+* L) : Prop where
  comp_eq : φ.comp b = c.comp a
  disjoint :
    letI := b.toAlgebra
    letI := c.toAlgebra
    ∀ (n : ℕ) (x : Fin n → K), LinearIndependent k x → LinearIndependent F (φ ∘ x)
  closure_eq_top : Subfield.closure (range c ∪ range φ) = ⊤

namespace IsDisjointCompositum

variable {a : k →+* F} {b : k →+* K} {c : F →+* L} {φ : K →+* L}

theorem refl (b : k →+* K) : IsDisjointCompositum (.id k) b b (.id K) :=
  ⟨rfl, fun _ _ independent ↦ independent, by simp⟩

section Linear

variable [Algebra k K] [Algebra F L]
  (h : IsDisjointCompositum a (algebraMap k K) (algebraMap F L) φ)
include h

theorem linearIndependent {ι : Type*} {x : ι → K} (hx : LinearIndependent k x) :
    LinearIndependent F (φ ∘ x) := by
  have disjoint := h.disjoint
  rw [toAlgebra_algebraMap, toAlgebra_algebraMap] at disjoint
  refine linearIndependent_iff_finset_linearIndependent.2 fun s ↦ ?_
  rw [← linearIndependent_equiv s.equivFin.symm]
  exact disjoint _ _ (hx.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))

theorem linearIndepOn [Algebra K L] [Algebra k L] [IsScalarTower k K L] (eq : φ = algebraMap K L)
    (s : Set K) (hs : LinearIndepOn k (algebraMap K L) s) : LinearIndepOn F (algebraMap K L) s :=
  eq ▸ h.linearIndependent (hs.of_comp (IsScalarTower.toAlgHom k K L).toLinearMap)

omit h [Algebra k K] [Algebra F L] in
theorem symm (h : IsDisjointCompositum a b c φ) : IsDisjointCompositum b a φ c := by
  algebraize [a, b, c, φ, c.comp a]
  have : IsScalarTower k K L := .of_algebraMap_eq' h.comp_eq.symm
  refine ⟨h.comp_eq.symm, fun n t ht ↦ ?_, union_comm _ _ ▸ h.closure_eq_top⟩
  rw [linearIndependent_iff_notMem_span] at ht ⊢
  exact fun i mem ↦ ht i (Submodule.mem_span_of_algebraMap_mem
    (linearIndepOn (k := k) (F := F) h rfl) (image_comp .. ▸ mem))

end Linear

end IsDisjointCompositum

end Field
