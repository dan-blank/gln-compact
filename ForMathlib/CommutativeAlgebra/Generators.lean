import ForMathlib.Derivation.Basic

open Set

section Adjoin

variable {R A B σ : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] {s : Set A}
  {a : A}

theorem RingHom.apply_mem_of_mem_adjoin [SetLike σ B] [SubsemiringClass σ B] (φ : A →+* B) {S : σ}
    (ha : a ∈ Algebra.adjoin R s) (scalars : ∀ c : R, φ (algebraMap R A c) ∈ S)
    (generators : ∀ x ∈ s, φ x ∈ S) : φ a ∈ S :=
  (Subsemiring.closure_le (t := (Subsemiring.ofClass S).comap φ)).2
    (union_subset (range_subset_iff.2 scalars) generators) ha

end Adjoin

namespace Valuation

variable {R K Γ : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {γ : Γ}

theorem lt_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s) (hγ : γ ≠ 0)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) (generators : ∀ y ∈ s, v y < γ) : v x < γ := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact generators y hy
  | zero => simpa using zero_lt_iff.2 hγ
  | add y z _ _ hy hz => exact v.map_add_lt hy hz
  | smul c y _ hy =>
    rw [Algebra.smul_def, v.map_mul]
    exact (mul_le_of_le_one_left' (scalars c)).trans_lt hy

theorem le_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) (generators : ∀ y ∈ s, v y ≤ γ) : v x ≤ γ :=
  le_of_forall_gt fun _ lt ↦
    v.lt_of_mem_span hx lt.ne_zero scalars fun y hy ↦ (generators y hy).trans_lt lt

end Valuation
