import GaussianModel.SteinbergForms.ArithmeticGroups.ReducedNorm
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

namespace SteinbergForms

open Function Module Matrix
open scoped MatrixGroups

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {R K : Type} [CommRing R] [Algebra F R] [Field K] [Algebra F K]

theorem exists_baseReducedTrace_eq_sum : ∃ a : Fin (n ^ 2) → B, ∀ x, algebraMap F B (baseReducedTrace x) = ∑ i, a i * x * (basisD B) i := by
  choose c h using fun i => exists_eq_baseReducedTrace ((basisD B).coord i)
  simp only [Basis.coord_apply] at h
  have d (z : B) : ∑ i, baseReducedTrace (z * (basisD B) i) • c i = z := sub_eq_zero.1 <| eq_zero_of_baseReducedTrace fun y => by
    rw [sub_mul, map_sub, sub_eq_zero]
    conv_rhs => rw [← (basisD B).sum_repr y, Finset.mul_sum]
    simp [Finset.sum_mul, ← h, mul_comm]
  let T : B →ₗ[F] B := ∑ i, LinearMap.mulLeftRight F (c i, (basisD B) i)
  have t (x) : T x = ∑ i, c i * x * (basisD B) i := by simp [T]
  have u := trace_unique T fun x y => by
    simp only [t, ← mul_assoc]
    conv_lhs => enter [2, i]; rw [mul_assoc, ← (basisD B).sum_repr (y * (basisD B) i), Finset.mul_sum]
    conv_rhs => enter [2, j]; rw [← d (c j * y), Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_comm]; simp [h, mul_assoc]
  have z : T 1 ≠ 0 := fun e => by simpa [t, ← h, Nat.cast_add_one_ne_zero] using congrArg baseReducedTrace e
  refine ⟨fun i => (n : F) • ((T 1)⁻¹ * c i), fun x => ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  conv_lhs => rw [← inv_mul_cancel₀ z, ← mul_smul_comm, ← u, t x]
  simp [Finset.mul_sum, Finset.smul_sum, mul_assoc]

theorem exists_sum_mul_mul (f : B →ₗ[F] B) : ∃ a : Fin (n ^ 2) → B, ∀ x, f x = ∑ i, a i * x * (basisD B) i := by
  obtain ⟨a, e⟩ := exists_baseReducedTrace_eq_sum (B := B)
  choose c h using fun i => exists_eq_baseReducedTrace ((basisD B).coord i)
  simp only [Basis.coord_apply] at h
  refine ⟨fun i => ∑ j, f ((basisD B) j) * a i * c j, fun x => ?_⟩
  conv_lhs => rw [← (basisD B).sum_repr x, map_sum]
  simp only [map_smul]
  simp only [Algebra.smul_def, Algebra.commutes]
  simp only [h, e, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

namespace Alg

theorem exists_sum_mul_mul (f : Alg B R →ₗ[R] Alg B R) : ∃ a : Fin (n ^ 2) → Alg B R, ∀ x, f x = ∑ i, a i * x * of R ((basisD B) i) := by
  choose a h using fun j => SteinbergForms.exists_sum_mul_mul (Algebra.linearMap F B ∘ₗ (basisD B).coord j)
  have e (j) (x : Alg B R) : algebraMap R _ ((basis B R).repr x j) = ∑ i, of R (a j i) * x * of R ((basisD B) i) := by
    induction x using induction with
    | add => simp [mul_add, add_mul, Finset.sum_add_distrib, *]
    | smul r x =>
      have := congrArg (of R) (h j x)
      simp only [LinearMap.comp_apply, Basis.coord_apply, Algebra.linearMap_apply, of_algebraMap, map_sum, map_mul] at this
      simp only [map_smul, Finsupp.smul_apply, repr_of, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, ← this]; simp [Algebra.smul_def]
  refine ⟨fun i => ∑ j, f (basis B R j) * of R (a j i), fun x => ?_⟩
  conv_lhs => rw [← (basis B R).sum_repr x, map_sum]
  simp only [map_smul]
  simp only [Algebra.smul_def, Algebra.commutes]
  simp only [e, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

@[simp] theorem finrank_eq : finrank K (Alg B K) = n ^ 2 := by simp [finrank_eq_card_basis (basis B K)]

instance instNontrivial [Nontrivial R] : Nontrivial (Alg B R) := (basis B R).repr.toEquiv.nontrivial

theorem bijective (ρ : Alg B K →ₐ[K] Mat K) : Bijective ρ :=
  have i : Injective ρ := injective ρ.toRingHom (.id K) ρ.commutes injective_id
  ⟨i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ρ.toLinearMap) (by simp [finrank_matrix, sq])).1 i⟩

instance : IsSimpleRing (Alg B K) := .of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.2 fun h => by
  obtain ⟨x, m, z : x ≠ 0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 h)
  obtain ⟨f, e⟩ := Projective.exists_dual_eq_one K z
  obtain ⟨a, s⟩ := exists_sum_mul_mul (Algebra.linearMap K (Alg B K) ∘ₗ f)
  rw [← I.one_mem_iff, ← map_one (algebraMap K (Alg B K)), ← e]
  exact (congrArg (· ∈ I) (s x)).mpr (sum_mem fun i _ => I.mul_mem_right _ _ (I.mul_mem_left _ _ m))

noncomputable def equivOf (ρ : B →ₐ[F] Mat K) : Alg B K ≃ₐ[K] Mat K :=
  .ofBijective (⟨lift (.id K) ρ.toRingHom fun a => (ρ.commutes a).trans (IsScalarTower.algebraMap_apply ..), lift_algebraMap _ _ _⟩ : _ →ₐ[K] _) (bijective _)

@[simp] theorem equivOf_of (ρ : B →ₐ[F] Mat K) (d) : equivOf ρ (of K d) = ρ d := lift_of (.id K) ρ.toRingHom _ d

end Alg

end SteinbergForms
