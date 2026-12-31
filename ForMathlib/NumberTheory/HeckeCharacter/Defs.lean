import ForMathlib.NumberTheory.NumberField.Ideals

noncomputable section
namespace HeckeCharacter
open Complex NumberField Filter AlgebraicNumberTheory
open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

structure IsHeckeCharacter (m : Ideal (𝓞 K)) (inf : K → ℂ) (ψ : Ideal (𝓞 K) →*₀ ℂ) : Prop where
  zero : ∀ I, ¬ IsCoprime I m → ψ I = 0
  principal : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m → ψ (Ideal.span {a}) = inf (a : K)

example : IsHeckeCharacter (⊤ : Ideal (𝓞 K)) (fun _ => 1) 1 :=
  ⟨fun I h => (h (isCoprime_ideal_top I)).elim,
    fun _ ha _ => MonoidWithZeroHom.one_apply_of_ne_zero (by simpa using ha)⟩

def normCoeff (ψ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  ∑ᶠ I ∈ {I : Ideal (𝓞 K) | Ideal.absNorm I = n}, ψ I

def level (m : Ideal (𝓞 K)) : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm m

structure IsMulOffZero (inf : K → ℂ) : Prop where
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → inf (x * y) = inf x * inf y
  ne : ∀ x, x ≠ 0 → inf x ≠ 0

section
variable {inf : K → ℂ}

theorem IsMulOffZero.map_one (hi : IsMulOffZero inf) : inf 1 = 1 := by
  have h := hi.mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  exact (mul_right_cancel₀ (hi.ne 1 one_ne_zero) ((one_mul (inf 1)).trans h)).symm

end

theorem level_pos (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : 0 < level m := by
  exact Nat.mul_pos (Int.natAbs_pos.2 (NumberField.discr_ne_zero K))
    (Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hm))

lemma normCoeff_eq_sum (ψ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : normCoeff ψ n = ∑ I ∈ idealsOfNorm K n, ψ I := by
  rw [normCoeff, finsum_mem_eq_finite_toFinset_sum]
  rfl

lemma normCoeff_zero (ψ : Ideal (𝓞 K) →*₀ ℂ) : normCoeff ψ 0 = 0 := by
  have h : idealsOfNorm K 0 = {0} := by
    ext I
    simp [Ideal.absNorm_eq_zero_iff]
  rw [normCoeff_eq_sum, h, Finset.sum_singleton, map_zero]

theorem hasSum_normCoeff_mul {ψ : Ideal (𝓞 K) →*₀ ℂ} {g : ℕ → ℂ} {S : ℂ}
    (h : HasSum (fun I => ψ I * g (Ideal.absNorm I)) S) : HasSum (fun n => normCoeff ψ n * g n) S := by
  refine (h.tsum_fiberwise Ideal.absNorm).congr_fun fun n => ?_
  rw [show Ideal.absNorm ⁻¹' ({n} : Set ℕ) = ↑(idealsOfNorm K n) by ext I; simp,
    Finset.tsum_subtype' _ fun I => ψ I * g (Ideal.absNorm I), normCoeff_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun I hI => by rw [mem_idealsOfNorm.1 hI]

def IsDefinedMod (m : Ideal (𝓞 K)) (inf : K → ℂ) (ψ : Ideal (𝓞 K) →*₀ ℂ) (f : Ideal (𝓞 K)) : Prop :=
  ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) m → a - 1 ∈ f → ψ (Ideal.span {a}) = inf (a : K)

def IsConductor (m : Ideal (𝓞 K)) (inf : K → ℂ) (ψ : Ideal (𝓞 K) →*₀ ℂ) : Prop :=
  ∀ m' : Ideal (𝓞 K), m ≤ m' → IsDefinedMod m inf ψ m' → m' = m

def conjChar (ψ : Ideal (𝓞 K) →*₀ ℂ) : Ideal (𝓞 K) →*₀ ℂ := (starRingEnd ℂ).toMonoidWithZeroHom.comp ψ

def IsTrivialChar (ψ : Ideal (𝓞 K) →*₀ ℂ) : Prop := ∀ J : Ideal (𝓞 K), J ≠ ⊥ → ψ J = 1

end HeckeCharacter
