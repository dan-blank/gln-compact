import ZilberPink.Siegel.PointCounting.Statement

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.Count.IdempotentFiltration
open Matrix

section ring
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜]

def PreservesIdempotentFiltration (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) : Prop := ∀ Y,
  (U * Y * (1 - U) = 0 → U * φ Y * (1 - U) = 0) ∧
  (U * Y = 0 ∧ Y * (1 - U) = 0 → U * φ Y = 0 ∧ φ Y * (1 - U) = 0)

theorem preservesIdempotentFiltration_iff (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) (hU : U * U = U) : PreservesIdempotentFiltration φ U ↔
    ∀ Y, U * φ (Y - U * Y * (1 - U)) * (1 - U) = 0 ∧ U * φ ((1 - U) * Y * U) = 0 ∧
      φ ((1 - U) * Y * U) * (1 - U) = 0 := by
  refine ⟨fun h Y => ⟨(h _).1 ?_, (h _).2 ⟨?_, ?_⟩⟩, fun h Y => ⟨fun k => ?_, fun k => ?_⟩⟩
  · linear_combination (norm := noncomm_ring) -(hU * (Y * (1 - U) * (1 - U))) - (U * Y) * hU
  · linear_combination (norm := noncomm_ring) -(hU * (Y * U))
  · linear_combination (norm := noncomm_ring) -(((1 - U) * Y) * hU)
  · have := (h Y).1
    rwa [k, sub_zero] at this
  · have e : (1 - U) * Y * U = Y := by linear_combination (norm := noncomm_ring) -(k.1 * U) - k.2
    have := (h Y).2
    rwa [e] at this

end ring

section mat
variable {n : Type} [Fintype n] [DecidableEq n]

def tensorToMatrixLinearMap (d : (n × n) × (n × n) → ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := Matrix.of fun i j => ∑ q : n × n, d ((i, j), q) * Y q.1 q.2
  map_add' Y Y' := by
    ext i j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a Y := by
    ext i j
    simp [Finset.mul_sum, mul_left_comm]

theorem of_basis (P : Matrix n n ℂ → Prop) (hadd : ∀ Y Y', P Y → P Y' → P (Y + Y'))
    (hsm : ∀ (a : ℂ) Y, P Y → P (a • Y)) (h0 : P 0) (h : ∀ q : n × n, P (single q.1 q.2 1))
    (Y : Matrix n n ℂ) : P Y := by
  refine Matrix.induction_on' Y h0 hadd fun i j x => ?_
  have := hsm x _ (h (i, j))
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this

variable {X : Type} (𝓡 : Subring (X → ℂ))

variable {𝓡}

end mat

variable {g K : ℕ}

abbrev I2 (g : ℕ) := Fin g ⊕ Fin g
abbrev I8 (g : ℕ) := (I2 g × I2 g) × (I2 g × I2 g)

def PeriodIdempotent (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (I2 g) (I2 g) ℂ := fromBlocks 1 (-τ) 0 0

theorem UU_mul_UU (τ σ : Matrix (Fin g) (Fin g) ℂ) : PeriodIdempotent τ * PeriodIdempotent σ = PeriodIdempotent σ := by
  simp [PeriodIdempotent, fromBlocks_multiply]

end SiegelZilberPink.Count.IdempotentFiltration
