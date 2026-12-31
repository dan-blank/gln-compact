import Reciprocity.FontaineMazur.Local.Periods.FrobeniusBound
import Reciprocity.FontaineMazur.Local.Periods.Module

noncomputable section

open PeriodRingTheory Filter Topology Polynomial Matrix FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Traces.Galois
open scoped Kronecker

namespace FontaineMazurTheory.Local.Periods

open Range (chi polynomialGaloisAction polynomialGaloisAction_C derivative_polynomialGaloisAction₂)

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {e : Ω →+* PadicAlgCl ℓ}
  {n : Type} [Fintype n] [DecidableEq n] {H : Subgroup Gal(Ω/ℚ)} {ρ : Gal(Ω/ℚ) → Matrix n n ℚ_[ℓ]} {w M M' : ℕ}

local notation "𝕜" => PadicAlgCl ℓ

def Constants.calculus (k : Constants ℓ) : Calculus ℚ_[ℓ] k.K (Bmax ℓ)[X] where
  c := k.c
  φ := frX ℓ k.degree
  d := (derivative (R := Bmax ℓ)).restrictScalars ℚ_[ℓ]
  leibniz _ _ := derivative_mul
  φ_c x := by rw [k.c_apply, polynomialFrobenius_C₂, k.fr_eq]
  d_c _ := derivative_C

variable {k : Constants ℓ} {A A' : Matrix n n (Bmax ℓ)[X]} {Φ N : Matrix n n k.K} (ι : k.K →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
  {v : n → PadicAlgCl ℓ} {α : PadicAlgCl ℓ}

theorem lower_of_dual {Φ N Φ' N' G : Matrix n n 𝕜} {Q u u' s : ℕ} (pos : 0 < Q) (sum : u + u' = 2 * s) (unit : IsUnit G)
    (hΦ : Φᵀ * G * Φ' = (Q : 𝕜) ^ s • G) (hN : G * N' = -Nᵀ * G)
    (upper : ∀ {v α} {j : ℕ}, v ≠ 0 → Φ' *ᵥ v = α • v → N' ^ j *ᵥ v = 0 → ∀ σ : 𝕜 →+* ℂ, ‖σ α‖ ^ 2 ≤ (Q : ℝ) ^ (u' + j - 1 : ℤ)) :
    IsUnit Φ ∧ ∀ {α v} {j : ℕ}, v ≠ 0 → Φᵀ *ᵥ v = α • v → Nᵀ ^ j *ᵥ v = 0 → ∀ σ : 𝕜 →+* ℂ, (Q : ℝ) ^ (u - j + 1 : ℤ) ≤ ‖σ α‖ ^ 2 := by
  have both : IsUnit (Φᵀ * G) := isUnit_of_mul_isUnit_left (y := Φ') <| by
    rw [hΦ, Algebra.smul_def]; exact ((pow_ne_zero s (Nat.cast_ne_zero.2 pos.ne' : (Q : 𝕜) ≠ 0)).isUnit.map _).mul unit
  have first := isUnit_of_mul_isUnit_left both
  refine ⟨(isUnit_transpose _).1 first, fun {α v j} ne eq zero σ => ?_⟩
  have hα : α ≠ 0 := by rintro rfl; exact ne (mulVec_injective_of_isUnit first (by simpa using eq))
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 unit v
  rw [mulVec_mulVec] at eq
  have bound := upper (v := v) (α := (Q : 𝕜) ^ s / α) (j := j) (by rintro rfl; simp at ne)
    (mulVec_injective_of_isUnit both (by rw [mulVec_mulVec, hΦ, mulVec_smul, eq, smul_smul, div_mul_cancel₀ _ hα, smul_mulVec]))
    (mulVec_injective_of_isUnit unit (by
      rw [mulVec_mulVec, (SemiconjBy.pow_right hN j).eq, neg_pow, ← mulVec_mulVec, ← mulVec_mulVec, zero]; simp)) σ
  have : 0 < ‖σ α‖ := by simpa
  rw [map_div₀, norm_div, div_pow, div_le_comm₀ (by positivity) (by positivity), map_pow, map_natCast, norm_pow, Complex.norm_natCast,
    ← pow_mul, ← zpow_natCast, ← zpow_sub₀ (by positivity)] at bound
  exact bound.trans_eq' (by congr 1; omega)

end FontaineMazurTheory.Local.Periods
