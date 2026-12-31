import Mathlib

noncomputable section
namespace QuaternionForms.Text.Examples
open Matrix

variable {K n : Type} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator ComplexOrder

def singular (a : Matrix n n ℂ) (j : n) : ℝ := √((isHermitian_conjTranspose_mul_self a).eigenvalues j)

theorem exists_singular (a : Matrix n n ℂ) : ∃ g h : unitaryGroup n ℂ, g.1 * a * h.1 = diagonal fun j => (singular a j : ℂ) := by
  have H := isHermitian_conjTranspose_mul_self a
  have d : (a * H.eigenvectorUnitary.1)ᴴ * (a * H.eigenvectorUnitary.1) = diagonal fun j => (singular a j : ℂ) ^ 2 := by
    convert H.conjStarAlgAut_star_eigenvectorUnitary using 1
    · simp [mul_assoc, star_eq_conjTranspose]
    · congr 1; ext j; simp [singular, ← Complex.ofReal_pow, Real.sq_sqrt (eigenvalues_conjTranspose_mul_self_nonneg a j)]
  generalize H.eigenvectorUnitary = h, singular a = s at d
  let c j : EuclideanSpace ℂ n := .toLp 2 fun i => (a * h.1) i j
  have o i j : inner ℂ (c i) (c j) = if i = j then (s i : ℂ) ^ 2 else 0 := by
    rw [← diagonal_apply fun j => (s j : ℂ) ^ 2, ← d, mul_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  obtain ⟨b, e⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ) (v := fun j => (s j : ℂ)⁻¹ • c j) (s := {j | s j ≠ 0})
    (by simp) <| orthonormal_iff_ite.2 fun ⟨i, p⟩ ⟨j, q⟩ => by
      change inner ℂ ((s i : ℂ)⁻¹ • c i) ((s j : ℂ)⁻¹ • c j) = _
      have : (s j : ℂ) ≠ 0 := mod_cast q
      simp only [inner_smul_left, inner_smul_right, o, Subtype.mk.injEq, map_inv₀, Complex.conj_ofReal]
      split_ifs with k; exacts [by subst k; field_simp, by simp]
  let g : unitaryGroup n ℂ := ⟨_, (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have : a * h.1 = g.1 * diagonal fun j => (s j : ℂ) := ext fun i j => by
    rw [mul_diagonal]; change c j i = b j i * _
    by_cases z : s j = 0
    · simp [z, (inner_self_eq_zero (𝕜 := ℂ)).1 ((o j j).trans (by simp [z]))]
    · have : (s j : ℂ) ≠ 0 := mod_cast z
      rw [e j z, PiLp.smul_apply, smul_eq_mul]; field_simp
  exact ⟨star g, h, by rw [mul_assoc, this, ← mul_assoc]; simp⟩

end QuaternionForms.Text.Examples
