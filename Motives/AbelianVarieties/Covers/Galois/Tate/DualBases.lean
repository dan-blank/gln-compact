import Motives.AbelianVarieties.Covers.Galois.TraceOnCosets

noncomputable section
namespace Cover.Galois.Tate
open Matrix Submodule
variable {K n : Type} [Field K] [Fintype n] [DecidableEq n] {A : Subalgebra K (Matrix n n K)} {x y : Matrix n n K}

variable (A) in
def Nondeg : Prop := ∀ x ∈ A, (∀ y ∈ A, (x * y).trace = 0) → x = 0

variable (A) in
structure Dual where
  ι : Type
  [fintype : Fintype ι]
  b : ι → Matrix n n K
  c : ι → Matrix n n K
  b_mem (i) : b i ∈ A
  c_mem (i) : c i ∈ A
  sum_b : ∀ x ∈ A, ∑ i, (x * c i).trace • b i = x
  sum_c : ∀ x ∈ A, ∑ i, (x * b i).trace • c i = x

attribute [instance] Dual.fintype

theorem trace_nil (h : IsNilpotent x) : x.trace = 0 := (isNilpotent_trace_of_isNilpotent h).eq_zero

theorem Nondeg.semisimple (h : Nondeg A) : IsSemisimpleRing A := by
  have : IsArtinianRing A := .of_finite K A
  refine IsArtinianRing.isSemisimpleRing_iff_jacobson.2 (eq_bot_iff.2 fun x hx => Subtype.ext (h x x.2 fun y hy => ?_))
  obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have := Ideal.pow_mem_pow (Ideal.mul_mem_right ⟨y, hy⟩ _ hx) k
  rw [hk] at this
  exact trace_nil ⟨k, congrArg Subtype.val this⟩

variable (A) in
structure Minimal (e : Matrix n n K) : Prop where
  mem : e ∈ A
  idem : e * e = e
  ne : e ≠ 0
  corner : ∀ x ∈ A, ∃ c : K, e * x * e = c • e

variable [CharZero K]

variable {Γ : Type} [Group Γ] (ρ : Γ →* Matrix n n K) (N : Subgroup Γ)

omit [CharZero K] in
theorem mem_adjoin : x ∈ Algebra.adjoin K (ρ '' N) ↔ x ∈ span K (ρ '' N) := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← N.coe_toSubmonoid, ← Submonoid.coe_map, Submonoid.closure_eq]

theorem Nondeg.normal [N.Normal] [Finite (Γ ⧸ N)] (h : Nondeg (Algebra.adjoin K (ρ '' .univ))) :
    Nondeg (Algebra.adjoin K (ρ '' N)) := fun x hx k => by
  refine h x (Algebra.adjoin_mono (Set.image_mono (Set.subset_univ _)) hx) fun y hy => ?_
  refine (span_le (p := (traceLinearMap n K K ∘ₗ LinearMap.mulLeft K x).ker)).2 ?_ ((mem_adjoin ρ ⊤).1 hy)
  rintro _ ⟨g, -, rfl⟩
  have conj (g) : ρ g * x * ρ g⁻¹ ∈ Algebra.adjoin K (ρ '' N) :=
    (span_le (p := (Algebra.adjoin K (ρ '' N)).toSubmodule.comap (LinearMap.mulLeftRight K (ρ g, ρ g⁻¹)))).2
      (by rintro _ ⟨a, ha, rfl⟩; exact Algebra.subset_adjoin ⟨_, ‹N.Normal›.conj_mem a ha g, by simp⟩)
      ((mem_adjoin ρ N).1 hx)
  have pow (j : ℕ) : ∃ z ∈ Algebra.adjoin K (ρ '' N), (x * ρ g) ^ (j + 1) = x * z * ρ (g ^ (j + 1)) := by
    induction j with
    | zero => exact ⟨1, Subalgebra.one_mem _, by simp⟩
    | succ j ih =>
      obtain ⟨z, hz, e⟩ := ih
      refine ⟨_, mul_mem hz (conj (g ^ (j + 1))), ?_⟩
      rw [pow_succ, e, pow_succ g (j + 1)]; simp only [mul_assoc, ← map_mul, inv_mul_cancel_left]
  refine trace_nil (.of_pow (m := N.index) (isNilpotent_of_traces fun j => ?_))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero N.index_ne_zero_of_finite j.succ_ne_zero)
  obtain ⟨z, hz, e⟩ := pow m
  rw [← hm] at e
  rw [← pow_mul, LinearMap.mulLeft_apply, e, mul_assoc, pow_mul]
  exact k _ (mul_mem hz (Algebra.subset_adjoin ⟨_, N.pow_mem (N.pow_index_mem g) _, rfl⟩))

end Cover.Galois.Tate
