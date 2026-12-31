import Mathlib

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Finset
variable {n : ℕ} {Q T : Matrix (Fin n) (Fin n) ℝ}

structure SymmetricFunctionalCalculus (Q T : Matrix (Fin n) (Fin n) ℝ) where
  F : (ℝ → ℝ) →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ
  s : Finset ℝ
  id : F id = T
  ext : ∀ f g, (∀ a ∈ s, f a = g a) → F f = F g
  eig : ∀ a ∈ s, ∃ v, v ≠ 0 ∧ T *ᵥ v = a • v
  pos : ∀ f, (∀ a ∈ s, 0 < f a) → (Q * F f).PosDef
  sym : ∀ f, (F f)ᵀ * Q = Q * F f
  exp : ∀ f, NormedSpace.exp (F f) = F (Real.exp ∘ f)
  tr : ∀ f, (∀ a ∈ s, 0 ≤ f a) → 0 ≤ (F f).trace

open scoped MatrixOrder in
theorem diag_ex (h : Q.PosDef) (s : Tᵀ * Q = Q * T) :
    ∃ (P P' : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), P * P' = 1 ∧ Q = P'ᵀ * P' ∧ T = P * diagonal d * P' := by
  obtain ⟨S, a, rfl⟩ : ∃ S : Matrix (Fin n) (Fin n) ℝ, Sᵀ = S ∧ S * S = Q :=
    ⟨CFC.sqrt Q, (CFC.sqrt_nonneg Q).posSemidef.1, CFC.sqrt_mul_sqrt_self Q h.posSemidef.nonneg⟩
  obtain ⟨R, r⟩ := (isUnit_of_mul_isUnit_left h.isUnit).exists_right_inv
  have r' := mul_eq_one_comm.1 r
  have t : Rᵀ * S = 1 := by rw [← a, ← transpose_mul, r, transpose_one]
  have H : (S * T * R).IsHermitian := by
    change (S * T * R)ᵀ = _
    rw [transpose_mul, transpose_mul, a]
    linear_combination (norm := noncomm_ring) Rᵀ * s * R + t * S * T * R - Rᵀ * Tᵀ * S * r
  obtain ⟨U, d, u, e⟩ : ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), U * Uᵀ = 1 ∧ S * T * R = U * diagonal d * Uᵀ :=
    ⟨H.eigenvectorUnitary, H.eigenvalues, H.eigenvectorUnitary.2.2, H.spectral_theorem⟩
  refine ⟨R * U, Uᵀ * S, d, ?_, ?_, ?_⟩
  · linear_combination (norm := noncomm_ring) R * u * S + r'
  · rw [transpose_mul, transpose_transpose, a]
    linear_combination (norm := noncomm_ring) -(S * u * S)
  · linear_combination (norm := noncomm_ring) R * e * S - r' * T * R * S - T * r'

end ShimuraZilberPink.L
