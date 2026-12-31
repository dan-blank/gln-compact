import Mathlib
import ForMathlib.Compatibility.Lemmas

open Matrix TensorProduct

namespace ArtinSoluble

def fitt (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Ideal R :=
  Ideal.span {d | ∃ (n : ℕ) (x : Fin n → M) (A : Matrix (Fin n) (Fin n) R),
    Submodule.span R (Set.range x) = ⊤ ∧ (∀ i, ∑ j, A i j • x j = 0) ∧ A.det = d}

variable {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_mem_fitt {x : ι → M} (hx : Submodule.span R (Set.range x) = ⊤) (A : Matrix ι ι R)
    (hA : ∀ i, ∑ j, A i j • x j = 0) : A.det ∈ fitt R M := by
  let e := (Fintype.equivFin ι).symm
  refine Ideal.subset_span ⟨_, x ∘ e, A.submatrix e e, by rwa [e.surjective.range_comp], fun i => ?_,
    det_submatrix_equiv_self _ _⟩
  exact (e.sum_comp fun j => A (e i) j • x j).trans (hA _)

theorem Fitting.det_mem_of_minors {κ : Type*} [Fintype κ] [DecidableEq κ] (I : Ideal R) (B : Matrix κ κ R)
    {e : ι → κ} (he : Function.Injective e) (h : ∀ f : ι → κ, (B.submatrix f e).det ∈ I) : B.det ∈ I := by
  have key : ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) R) (e : ι → Fin n), Function.Injective e →
      (∀ f, (B.submatrix f e).det ∈ I) → B.det ∈ I := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    intro B e he h
    by_cases hs : Function.Surjective e
    · rw [← det_submatrix_equiv_self (Equiv.ofBijective e ⟨he, hs⟩)]; exact h e
    obtain ⟨j, hj⟩ := not_forall.1 hs
    cases n with
    | zero => exact j.elim0
    | succ n =>
      choose e' he' using fun i => Fin.exists_succAbove_eq (not_exists.1 hj i)
      obtain rfl : j.succAbove ∘ e' = e := funext he'
      rw [det_succ_column B j]
      exact I.sum_mem fun i _ => I.mul_mem_left _ (ih n n.lt_succ_self _ e' he.of_comp fun f => h _)
  let g := Fintype.equivFin κ
  rw [← det_submatrix_equiv_self g.symm]
  refine key _ _ (g ∘ e) (g.injective.comp he) fun f => ?_
  convert h (g.symm ∘ f) using 2
  ext; simp

theorem fitt_le_iff {y : ι → M} (hy : Submodule.span R (Set.range y) = ⊤) {I : Ideal R} :
    fitt R M ≤ I ↔ ∀ A : Matrix ι ι R, (∀ i, ∑ j, A i j • y j = 0) → A.det ∈ I := by
  refine ⟨fun h A hA => h (det_mem_fitt hy A hA), fun h => Ideal.span_le.2 ?_⟩
  rintro _ ⟨n, x, A, hx, hA, rfl⟩
  choose P hP using fun i => (Submodule.mem_span_range_iff_exists_fun R).1 (hy ▸ Submodule.mem_top (x := x i))
  choose Q hQ using fun i => (Submodule.mem_span_range_iff_exists_fun R).1 (hx ▸ Submodule.mem_top (x := y i))
  have hv : ∀ v : Fin n → R, ∑ j, (∑ k, v k * P k j) • y j = ∑ k, v k • x k := fun v => by
    simp_rw [← hP, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm
  have : A.det = (fromBlocks A 0 (-of Q) (1 : Matrix ι ι R) * fromBlocks 1 (of P) 0 1).det := by simp
  rw [SetLike.mem_coe, this, fromBlocks_multiply]
  refine Fitting.det_mem_of_minors I _ Sum.inr_injective fun f => h _ fun i => ?_
  simp only [submatrix_apply, Matrix.mul_one, add_zero, Matrix.neg_mul]
  rcases f i with k | k
  · simpa [Matrix.mul_apply, hv] using hA k
  · simp [Matrix.mul_apply, add_smul, Finset.sum_add_distrib, hv, hQ, Matrix.one_apply]

theorem fitt_le_iff_of_surjective {π : (ι → R) →ₗ[R] M} (hπ : Function.Surjective π) {I : Ideal R} :
    fitt R M ≤ I ↔ ∀ A : Matrix ι ι R, (∀ i, π (A i) = 0) → A.det ∈ I := by
  have h := fun v => (π.pi_apply_eq_sum_univ v).symm
  rw [fitt_le_iff (y := fun i => π fun j => if i = j then 1 else 0)]
  · simp only [h]
  · refine eq_top_iff.2 fun m _ => (Submodule.mem_span_range_iff_exists_fun R).2 ?_
    simpa only [h] using hπ m

theorem Fitting.det_mem_of_span {I : Ideal R} {L : Set (ι → R)}
    (h : ∀ A : Matrix ι ι R, (∀ i, A i ∈ L) → A.det ∈ I) (A : Matrix ι ι R)
    (hA : ∀ i, A i ∈ Submodule.span R L) : A.det ∈ I := by
  choose n c v hv using fun i => Submodule.mem_span_set'.1 (hA i)
  have : A.det = (detRowAlternating (R := R) (n := ι)).toMultilinearMap fun i => ∑ k, c i k • (v i k).1 := by
    simp only [hv]; rfl
  rw [this, MultilinearMap.map_sum]
  refine I.sum_mem fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact I.smul_mem _ (h (of fun i => (v i (r i)).1) fun i => (v i (r i)).2)

theorem map_fitt_le [Module S N] {φ : R →+* S} (f : M →ₛₗ[φ] N) (hf : Submodule.span S (Set.range f) = ⊤) :
    (fitt R M).map φ ≤ fitt S N := by
  refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
  rintro _ ⟨n, x, A, hx, hA, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.map_det]
  refine det_mem_fitt (x := f ∘ x) ?_ _ fun i => by simpa using congrArg f (hA i)
  rw [eq_top_iff, ← hf, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hx ▸ Submodule.mem_top (x := m))
  exact (Submodule.mem_span_range_iff_exists_fun S).2 ⟨φ ∘ c, by simp⟩

theorem map_fitt_le_of_surjective [Module S N] {φ : R →+* S} (f : M →ₛₗ[φ] N) (hf : Function.Surjective f) :
    (fitt R M).map φ ≤ fitt S N := map_fitt_le f (by simp [hf.range_eq])

theorem fitt_le_of_surjective [Module R N] (f : M →ₗ[R] N) (hf : Function.Surjective f) : fitt R M ≤ fitt R N := by
  simpa using map_fitt_le_of_surjective f hf

theorem fitt_congr [Module R N] (e : M ≃ₗ[R] N) : fitt R M = fitt R N :=
  le_antisymm (fitt_le_of_surjective e.toLinearMap e.surjective)
    (fitt_le_of_surjective e.symm.toLinearMap e.symm.surjective)

theorem fitt_le_annihilator : fitt R M ≤ Module.annihilator R M := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨n, x, A, hx, hA, rfl⟩
  rw [SetLike.mem_coe, ← Submodule.annihilator_top, ← hx, Submodule.mem_annihilator_span]
  rintro ⟨_, k, rfl⟩
  have : ∑ j, (A.adjugate * A) k j • x j = 0 := by
    simp_rw [Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]; simp [← Finset.smul_sum, hA]
  simpa [adjugate_mul, Matrix.one_apply] using this

theorem fitt_eq_top_iff : fitt R M = ⊤ ↔ Subsingleton M := by
  refine ⟨fun h => Module.annihilator_eq_top_iff.1 (eq_top_iff.2 (h ▸ fitt_le_annihilator)), fun h => ?_⟩
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, 0, 1, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, det_one⟩

theorem fitt_of_exact_matrix (A : Matrix ι ι R) {π : (ι → R) →ₗ[R] M} (hπ : Function.Surjective π)
    (h : Function.Exact A.mulVec π) : fitt R M = Ideal.span {A.det} := by
  refine eq_of_forall_ge_iff fun I => ?_
  rw [fitt_le_iff_of_surjective hπ, Ideal.span_singleton_le_iff_mem]
  refine ⟨fun H => det_transpose A ▸ H Aᵀ fun i => (h _).2 ⟨Pi.single i 1, by ext; simp⟩, fun H B hB => ?_⟩
  choose C hC using fun i => (h _).1 (hB i)
  have : Bᵀ = A * (of C)ᵀ := by ext i j; exact (congrFun (hC j) i).symm
  rw [← det_transpose, this, det_mul]
  exact I.mul_mem_right _ H

theorem fitt_coker_matrix (A : Matrix ι ι R) :
    fitt R ((ι → R) ⧸ LinearMap.range A.mulVecLin) = Ideal.span {A.det} :=
  fitt_of_exact_matrix A (Submodule.mkQ_surjective _) A.mulVecLin.exact_map_mkQ_range

theorem Fitting.associated_of_span_eq [IsLocalRing R] {a b : R} (h : Ideal.span {a} = Ideal.span {b}) :
    Associated a b := by
  obtain ⟨u, rfl⟩ := Ideal.span_singleton_le_span_singleton.1 h.ge
  obtain ⟨v, hv⟩ := Ideal.span_singleton_le_span_singleton.1 h.le
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (u * v) with H | H
  · exact associated_mul_unit_right _ _ (isUnit_of_mul_isUnit_left H)
  · obtain rfl : a = 0 := H.mul_left_eq_zero.1 (by linear_combination hv)
    simp

end ArtinSoluble
