import Mathlib
namespace ArtinSoluble.FlatColon
open IsLocalRing Polynomial
variable {A C : Type} [CommRing A] [CommRing C] [Algebra A C] [Module.Flat A C] {I J : Ideal A}

theorem mem {a : A} (h : ∀ x, a * x ∈ I → x ∈ J) {y : C} (k : algebraMap A C a * y ∈ I.map (algebraMap A C)) : y ∈ J.map (algebraMap A C) := by
  have z (I : Ideal A) (y : C) : y ∈ I.map (algebraMap A C) ↔ y ⊗ₜ[A] (1 : A ⧸ I) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot C I).injective]; rfl
  let f := LinearMap.toSpanSingleton A (A ⧸ I) (a • 1)
  have inj := Module.Flat.lTensor_preserves_injective_linearMap (M := C) _ (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ f le_rfl le_rfl))
  refine Ideal.map_mono (I := LinearMap.ker f) (fun x (e : Ideal.Quotient.mk I (x * (a * 1)) = 0) => h x ?_) ((z _ _).2 (inj ?_))
  · rwa [Ideal.Quotient.eq_zero_iff_mem, mul_one, mul_comm] at e
  · change y ⊗ₜ[A] ((1 : A) • a • (1 : A ⧸ I)) = 0
    rwa [one_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, ← z]

theorem prime (h : I.IsPrime) {a : A} (n : a ∉ I) {y : C} : algebraMap A C a * y ∈ I.map (algebraMap A C) → y ∈ I.map (algebraMap A C) :=
  mem fun _ m => (h.mem_or_mem m).resolve_left n

variable [IsLocalRing A]

variable [IsNoetherianRing A] [IsLocalRing C] [IsNoetherianRing C] (ne : (maximalIdeal A).map (algebraMap A C) ≠ ⊤) {c : C}
  (hc : ∀ y, c * y ∈ (maximalIdeal A).map (algebraMap A C) → y ∈ (maximalIdeal A).map (algebraMap A C))
include ne hc

theorem regular {y : C} (h : c * y ∈ I.map (algebraMap A C)) : y ∈ I.map (algebraMap A C) := by
  have key (n : ℕ) (J : Ideal A) (le : I ≤ J) (pw : maximalIdeal A ^ n ≤ J) : y ∈ J.map (algebraMap A C) := by
    induction n generalizing J with
    | zero => exact Ideal.map_mono pw (by simp [Ideal.map_top])
    | succ n ih =>
    induction J using IsNoetherian.induction with | hgt J big
    by_cases k : maximalIdeal A ^ n ≤ J
    · exact ih J le k
    obtain ⟨a, a1, a2⟩ := SetLike.not_le_iff_exists.1 k
    have := big (Ideal.span {a} ⊔ J) (right_lt_sup.2 (by simpa)) (le_sup_of_le_right le) (le_sup_of_le_right pw)
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton_sup] at this
    obtain ⟨z, w, hw, rfl⟩ := this
    refine add_mem (Ideal.map_mono pw ?_) hw
    rw [pow_succ', Ideal.map_mul]
    refine Ideal.mul_mem_mul (hc _ (mem (I := J) (J := maximalIdeal A) (a := a) (fun x m u => a2 ((Ideal.mul_unit_mem_iff_mem J u).1 m)) ?_)) (Ideal.mem_map_of_mem _ a1)
    convert sub_mem (Ideal.map_mono le h) (Ideal.mul_mem_left _ c hw) using 1; ring
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ ne).le ((Submodule.mem_iInf _).2 fun n => ?_))
  have := key n _ le_sup_left le_sup_right
  rw [Ideal.map_sup, Ideal.map_pow, sup_comm] at this
  rw [Ideal.smul_top_eq_map]; exact Ideal.mem_quotient_iff_mem_sup.2 this

end ArtinSoluble.FlatColon
