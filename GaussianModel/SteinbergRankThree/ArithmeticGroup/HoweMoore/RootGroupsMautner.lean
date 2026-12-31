import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Algebra.Group.Matrix

namespace SteinbergRankThree.Howe

open Filter Topology
open Matrix hiding transvection
open Matrix.SpecialLinearGroup (transvection transvection_coe diag2n)
open scoped MatrixGroups

variable {K α : Type*} [NontriviallyNormedField K] {i j : Fin 3}

theorem seminorm_mul_mul {H : Type*} [Group H] (ν : GroupSeminorm H) {u v} (a : ν u = 0) (b : ν v = 0) (g) : ν (u * g * v) = ν g := by
  have k {u v} (a : ν u = 0) (b : ν v = 0) (g) : ν (u * g * v) ≤ ν g := by linarith [map_mul_le_add ν (u * g) v, map_mul_le_add ν u g]
  exact (k a b g).antisymm (by simpa [mul_assoc] using k (u := u⁻¹) (v := v⁻¹) (by simpa) (by simpa) (u * g * v))

theorem exists_conj {x y : Fin 3 → K} (hx : x ≠ 0) (hy : y ≠ 0) (h : y ⬝ᵥ x = 0) :
    ∃ k : SL(3, K), ∀ t, (k * transvection zero_ne_one t * k⁻¹).1 = 1 + t • vecMulVec x y := by
  have d {x : Fin 3 → K} (h : x ≠ 0) : ∃ z, x ⬝ᵥ z = 1 := by
    obtain ⟨i, hi : x i ≠ 0⟩ := Function.ne_iff.1 h
    exact ⟨Pi.single i (x i)⁻¹, by simp [hi]⟩
  obtain ⟨z, hz⟩ := d hx
  obtain ⟨w, hw⟩ := d hy
  obtain ⟨k, hk⟩ : ∃ k : SL(3, K), k.1 = (of ![x, w, z ⨯₃ y])ᵀ := by
    refine ⟨⟨(of ![x, w, z ⨯₃ y])ᵀ, (det_transpose _).trans ?_⟩, rfl⟩
    refine (triple_product_eq_det ..).symm.trans ?_
    rw [← triple_product_permutation, cross_dot_cross, h, hw, dotProduct_comm, hz]; simp
  refine ⟨k, fun t => ?_⟩
  have : k.1 * single 0 1 t = t • vecMulVec x y * k.1 := by
    rw [smul_mul, vecMulVec_mul, hk, vecMul_transpose]
    ext a b
    fin_cases b <;> simp [vecMulVec_apply, dotProduct_comm _ y, h, hw, mul_comm]
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, transvection_coe, mul_one_add, this, ← one_add_mul, mul_assoc, ← SpecialLinearGroup.coe_mul]
  simp

variable [ProperSpace K]

theorem exists_direction (l : Ultrafilter α) {x : α → Fin 3 → K} (h : ∀ a, x a ≠ 0) :
    ∃ c : α → K, (∀ a, ‖c a‖ = ‖x a‖⁻¹) ∧ ∃ y ≠ 0, Tendsto (fun a => c a • x a) l (𝓝 y) := by
  have (a : α) : ∃ c : K, ‖c‖ = ‖x a‖⁻¹ := by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖x a i‖
    exact ⟨(x a i)⁻¹, by rw [norm_inv, (norm_le_pi_norm (x a) i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)]⟩
  choose c hc using this
  obtain ⟨y, m, t⟩ := (isCompact_sphere (0 : Fin 3 → K) 1).ultrafilter_le_nhds' (l.map fun a => c a • x a)
    (Ultrafilter.mem_map.2 (univ_mem' fun a => by simp [norm_smul, hc, h]))
  exact ⟨c, hc, y, by rintro rfl; simp at m, t⟩

end SteinbergRankThree.Howe
