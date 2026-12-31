import ForMathlib.Compatibility02.Lemmas

open Filter Topology
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {m n R 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

theorem dotProduct_transpose_mul_mul_mulVec [CommSemiring R] (Q : Matrix m m R) (B : Matrix m n R)
    (u v : n → R) : u ⬝ᵥ (Bᵀ * Q * B) *ᵥ v = B *ᵥ u ⬝ᵥ Q *ᵥ B *ᵥ v := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem PosSemidef.dotProduct_mulVec_sq_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (u v : n → ℝ) :
    (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  classical
  have symm : Q.toBilin'.IsSymm := isSymm_toBilin'_iff_isSymm.2 (by simpa using hQ.isHermitian)
  simpa only [toBilin'_apply'] using Q.toBilin'.apply_sq_le_of_symm
    (fun w ↦ by simpa [toBilin'_apply'] using hQ.dotProduct_mulVec_nonneg w)
    (LinearMap.BilinForm.isSymm_iff.1 symm) u v

section Inverse

variable [DecidableEq n] {Q : Matrix n n ℝ}

theorem PosDef.mulVec_inv_mulVec (hQ : Q.PosDef) (v : n → ℝ) : Q *ᵥ Q⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hQ.det_pos.ne'.isUnit, one_mulVec]

theorem PosDef.dotProduct_sq_le_inv_mul (hQ : Q.PosDef) (v x : n → ℝ) :
    (v ⬝ᵥ x) ^ 2 ≤ (v ⬝ᵥ Q⁻¹ *ᵥ v) * (x ⬝ᵥ Q *ᵥ x) := by
  simpa only [hQ.mulVec_inv_mulVec, dotProduct_comm _ v, mul_comm]
    using hQ.posSemidef.dotProduct_mulVec_sq_le x (Q⁻¹ *ᵥ v)

theorem PosDef.dotProduct_mulVec_le_trace_mul {N : Matrix n n ℝ} (hQ : Q.PosDef) (hN : N.PosSemidef)
    (x : n → ℝ) : x ⬝ᵥ N *ᵥ x ≤ (Q⁻¹ * N).trace * (x ⬝ᵥ Q *ᵥ x) := by
  obtain ⟨B, rfl : N = Bᵀ * B⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hN.nonneg
  calc x ⬝ᵥ (Bᵀ * B) *ᵥ x = ∑ i, (B i ⬝ᵥ x) ^ 2 := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        simp only [sq]
        rfl
    _ ≤ ∑ i, (B i ⬝ᵥ Q⁻¹ *ᵥ B i) * (x ⬝ᵥ Q *ᵥ x) := by grw [hQ.dotProduct_sq_le_inv_mul (B _) x]
    _ = (Q⁻¹ * (Bᵀ * B)).trace * (x ⬝ᵥ Q *ᵥ x) := by
        rw [← Finset.sum_mul, ← Matrix.mul_assoc, trace_mul_comm]
        rfl

end Inverse

theorem PosDef.exists_pos_mul_dotProduct_self_le {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ c > (0 : ℝ), ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v := by
  classical
  obtain ⟨c, pos, small⟩ := exists_pos_mul_lt one_pos Q⁻¹.trace
  refine ⟨c, pos, fun v ↦ ?_⟩
  have le : v ⬝ᵥ v ≤ Q⁻¹.trace * (v ⬝ᵥ Q *ᵥ v) := by
    simpa using hQ.dotProduct_mulVec_le_trace_mul .one v
  grw [le, ← mul_assoc, mul_comm c, small, one_mul]
  exact hQ.posSemidef.dotProduct_mulVec_nonneg v

theorem PosDef.eventually_le_two_mul {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∀ᶠ Q' in 𝓝 Q, ∀ v, v ⬝ᵥ Q *ᵥ v ≤ 2 * (v ⬝ᵥ Q' *ᵥ v) := by
  classical
  have small : ∀ᶠ Q' in 𝓝 Q, (Q⁻¹ * ((Q - Q')ᵀ * Q⁻¹ * (Q - Q'))).trace ≤ 4⁻¹ :=
    (Continuous.tendsto (by fun_prop) Q).eventually_le_const (by simp)
  filter_upwards [small] with Q' small v
  set D := Q - Q'
  have nonneg : 0 ≤ v ⬝ᵥ Q *ᵥ v := hQ.posSemidef.dotProduct_mulVec_nonneg v
  have gram : (Dᵀ * Q⁻¹ * D).PosSemidef := hQ.inv.posSemidef.conjTranspose_mul_mul_same D
  have close : v ⬝ᵥ D *ᵥ v ≤ v ⬝ᵥ Q *ᵥ v / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    grw [dotProduct_comm, hQ.dotProduct_sq_le_inv_mul, ← dotProduct_transpose_mul_mul_mulVec,
      hQ.dotProduct_mulVec_le_trace_mul gram, small]
    exact le_of_eq (by ring)
  rw [sub_mulVec, dotProduct_sub] at close
  linarith

end Matrix
