import GaussianModel.MaassForms.Automorphic.AdelicLift.SelbergKernel
import GaussianModel.MaassForms.Automorphic.SpectralGap.Main

noncomputable section
namespace Maass.Automorphic.Exists
open Adelic Lift UpperHalfPlane Filter Topology MeasureTheory Set
open scoped MatrixGroups RealInnerProductSpace

variable {ℓ : ℕ} [Fact ℓ.Prime]

def Word : ℕ → Bool → G ℓ → Prop
  | 0, _, g => g ∈ Γe ℓ
  | n + 1, p, g => ∃ i, rat (slToRationalGL (adjacentEdgeMatrix ℓ p i)) ∉ Γe ℓ ∧ Word n (!p) ((rat (slToRationalGL (adjacentEdgeMatrix ℓ p i)))⁻¹ * g)

theorem Word.mul {n p} {g u v : G ℓ} (h : Word n p g) (a : u ∈ Γe ℓ) (b : v ∈ Γe ℓ) : Word n p (u * g * v) := by
  induction n generalizing p g u with
  | zero => exact mul_mem (mul_mem a h) b
  | succ n k =>
    obtain ⟨i, z, h⟩ := h
    obtain ⟨j, m, -⟩ := existsUnique_adjacentEdgeMatrix (mul_mem (Γe_le p a) (Operators.rat_adjacentEdgeMatrix_mem p i))
    exact ⟨j, fun c => z ((mul_mem_cancel_left a).1 ((mul_mem_cancel_left (inv_mem c)).1 m)), by simpa [mul_assoc] using k h m⟩

theorem Word.grows {n p} {g : G ℓ} (h : Word n p g) : ∃ (γ : SL(2, ℚ)) (j : Fin 2), (rat (slToRationalGL γ))⁻¹ * g ∈ Γe ℓ ∧
    let x := ‖(γ 0 j : ℚ_[ℓ])‖; let y := ‖(γ 1 j : ℚ_[ℓ])‖
    if p then y < x ∧ 1 ≤ x ∧ (1 ≤ n → 1 < x) else x ≤ y ∧ 1 ≤ y ∧ (2 ≤ n → 1 < y) := by
  induction n generalizing p g with
  | zero => exact ⟨1, if p then 0 else 1, by simpa [Word] using h, by cases p <;> simp⟩
  | succ n k =>
    obtain ⟨i, z, h⟩ := h
    obtain ⟨γ, j, m, k⟩ := k h
    refine ⟨adjacentEdgeMatrix ℓ p i * γ, j, by simpa [mul_assoc] using m, ?_⟩
    have s := adjacentEdgeMatrix_mem (ℓ := ℓ) p i
    have u {a x : ℚ_[ℓ]} (l : ‖a‖ ≤ 1) : ‖a * x‖ ≤ ‖x‖ := by grw [norm_mul, l, one_mul]
    have o : 1 < (ℓ : ℝ) := mod_cast Nat.Prime.one_lt Fact.out
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Rat.cast_add, Rat.cast_mul]
    generalize adjacentEdgeMatrix ℓ p i = σ, (γ 0 j : ℚ_[ℓ]) = x, (γ 1 j : ℚ_[ℓ]) = y at *
    cases p <;> [rw [rat_mem_Γe_even s] at z; rw [rat_mem_Γe_odd s] at z] <;> obtain ⟨a, b, c, d⟩ := s <;> simp [-Padic.eq_padicNorm] at a b c d z k ⊢
    · have e : ‖σ 1 0 * x‖ = ‖x‖ := by rw [norm_mul, c.antisymm z, one_mul]
      have l := (u (x := y) d).trans_lt k.1
      rw [Padic.add_eq_max_of_ne (q := (σ 1 0 : ℚ_[ℓ]) * x) (e ▸ l.ne'), e, max_eq_left l.le]
      exact ⟨(Padic.nonarchimedean _ _).trans (max_le (u a) ((u b).trans k.1.le)), k.2⟩
    · have e : ‖y‖ < ‖σ 0 1 * y‖ := by rw [norm_mul]; exact lt_mul_left (by linarith) (o.trans_le ((one_le_inv_mul₀ (by positivity)).1 z))
      have l := ((u a).trans k.1).trans_lt e
      rw [Padic.add_eq_max_of_ne l.ne, max_eq_right l.le]
      exact ⟨((Padic.nonarchimedean _ _).trans (max_le ((u (by nlinarith)).trans k.1) (u d))).trans_lt e, by linarith, by linarith⟩

theorem Word.ne_one {n p} {g : G ℓ} (h : Word (n + 1) p g) : g ∈ Γ ℓ ∧ g ≠ 1 := by
  obtain ⟨γ, j, m, k⟩ := h.grows
  refine ⟨(mul_mem_cancel_left (inv_mem (show rat (slToRationalGL γ) ∈ Γ ℓ from ⟨_, rfl⟩))).1 (Subgroup.map_le_range _ _ m), ?_⟩
  rintro rfl
  obtain _ | n := n
  · simp [Word] at h
  obtain ⟨a, b, c, d⟩ := rat_mem_Γv.1 (Γe_le false (by simpa using m))
  cases p <;> fin_cases j <;> simp [-Padic.eq_padicNorm] at a b c d k <;> linarith

end Maass.Automorphic.Exists
