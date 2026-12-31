import ZilberPink.Shimura.CanonicalModels.Statements
import ZilberPink.Shimura.HermitianDomains.Chart

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.CanonicalModels.DomainSpanProjector
open Matrix Complex Filter Topology ShimuraZilberPink.L
open NormedSpace (exp)
variable {D : LieLatticeDatum} {e : SquareMatrix₁₁ D.n ℝ} {u v : CoordVector D.n ℝ}

theorem eq_zero_of_trace_mul_adjoint_eq_zero {n : ℕ} {Q m m' : SquareMatrix₁₁ n ℝ} (h : Q.PosDef) (s : mᵀ * Q = Q * m') (t : (m * m').trace = 0) : m = 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := diag_ex h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have it : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have k : (P' * m * P)ᴴ = P' * m' * P := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * s * P - Pᵀ * mᵀ * P'ᵀ * i' + it * P' * m' * P
  have z : P' * m * P = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [k, show P' * m * P * (P' * m' * P) = P' * (m * m') * P by
      linear_combination (norm := noncomm_ring) P' * m * i * m' * P, trace_mul_cycle, i, one_mul, t])
  linear_combination (norm := noncomm_ring) P * z * P' - i * m * P * P' - m * i

variable (h : IsSpanProjector D e)
include h
omit h
end ShimuraZilberPink.CanonicalModels.DomainSpanProjector
