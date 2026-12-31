import ForMathlib.Elimination.Root.Derivative

open MvPolynomial Set

namespace Size

variable {R : Type*} [CommRing R] {K : Type*} [Field K] {ι κ τ : Type*} [Fintype κ]
variable {σ : GrowthScale} {s g : ℕ}

theorem hasSmallRelation_of_mem_smallRoots [IsDomain R] {S : Set R} {A : Type*} [CommRing A]
    [Algebra A R] {x : κ → R} [Finite τ] (hS : S ⊆ range (algebraMap A R))
    (hx : AlgebraicIndependent A x) (card : Fintype.card κ ≤ σ.dim s) {t : τ → R}
    (ht : ∀ i, t i ∈ smallRoots (σ s) (S ∪ range x)) (dependent : ¬ AlgebraicIndependent A t) :
    HasSmallRelation (σ (s + 10)) S t :=
  hasSmallRelation_of_not_algebraicIndependent hS hx (fun j ↦ mem_smallRoots_of_mem (by simp))
    (fun _ ↦ hasSmallRelation_option card) ht dependent

variable {S : Set K} {a : K}

theorem mem_smallRoots_of_isAlgebraic_adjoin {k ν : Type*} [Field k] [Algebra k K] [Finite ν]
    (hS : S ⊆ range (algebraMap k K)) {x : κ → K} (hx : AlgebraicIndependent k x) {y : ν → K}
    (card : Fintype.card κ ≤ σ.dim s) (hy : ∀ i, y i ∈ smallRoots (σ s) (S ∪ range x))
    (ha : a ∈ smallRoots (σ s) (S ∪ range x))
    (alg : IsAlgebraic (IntermediateField.adjoin k (range y)) a) :
    a ∈ smallRoots (σ (s + 10)) (S ∪ range y) := by
  obtain ⟨J, free, algebraic⟩ := exists_algebraicIndependent_restrict k y
  have over_J : IsAlgebraic (Algebra.adjoin k (range fun j : J ↦ y j)) a :=
    (IntermediateField.isAlgebraic_adjoin_iff.1 alg).adjoin_of_forall_isAlgebraic
      fun x hx ↦ forall_mem_range.2 algebraic x hx.1
  have related : HasSmallRelation (σ (s + 10)) S (Option.elim · a fun j : J ↦ y j) :=
    hasSmallRelation_of_mem_smallRoots hS hx card (Option.rec ha (hy ·))
      fun independent ↦ (AlgebraicIndependent.option_iff.1 independent).2 over_J
  have root : a ∈ smallRoots (σ (s + 10)) (S ∪ range fun j : J ↦ y j) :=
    related.or_mem_smallRoots_of_optionElim.resolve_left (·.not_algebraicIndependent hS free)
  exact smallRoots_mono le_rfl (union_subset_union_right S (range_comp_subset_range _ y)) root

end Size
