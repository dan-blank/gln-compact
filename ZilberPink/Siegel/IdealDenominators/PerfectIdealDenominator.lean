import ZilberPink.Siegel.AuxiliaryStatements
import ZilberPink.Siegel.IdealDenominators.KillingOperator

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace IntegralMatrixEigenvalues
variable {g : ℕ}

open scoped MatrixOrder in
theorem exists_root {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) :
    ∃ P : Matrix n n ℝ, Pᵀ * P = Q := by
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  exact ⟨P, by rw [hP, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩

theorem toR_mul (A B : Mat g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_sub (A B : Mat g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem toR_add (A B : Mat g ℚ) : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
theorem toR_smul (a : ℚ) (A : Mat g ℚ) : toR (a • A) = (a : ℝ) • toR A := by ext i j; simp [toR]
theorem toR_zero : toR (0 : Mat g ℚ) = 0 := by ext i j; simp [toR]
theorem toR_toQ (A : Mat g ℤ) : toR (toQ A) = A.map (Int.castRingHom ℝ) := by ext i j; simp [toR, toQ]
theorem toR_trace (A : Mat g ℚ) : (toR A).trace = (A.trace : ℚ) :=
  (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
theorem toR_mem_rs_of_mem {𝔩 : Lie g} {A : Mat g ℚ} (h : A ∈ 𝔩) : toR A ∈ rs 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩

theorem rs_le_of_forall_toR_mem {𝔩 : Lie g} (W : Submodule ℝ (Mat g ℝ)) (h : ∀ A ∈ 𝔩, toR A ∈ W) : rs 𝔩 ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

theorem isSymplecticLie_on_rs {𝔩 : Lie g} (h : InSymplecticLieAlgebra₂ 𝔩) : ∀ Y ∈ rs 𝔩, IsSymplecticLie Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have h1 := congrArg toR (h A hA)
    have hJ : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [toR, J, Matrix.one_apply, apply_ite]
    rw [toR_add, toR_mul, toR_mul, hJ, toR_zero] at h1
    exact h1
  | zero => simp [IsSymplecticLie]
  | add x y _ _ hx hy =>
    unfold IsSymplecticLie at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold IsSymplecticLie at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

theorem commutator_mem_rs_of_le_normalizer {𝔥 𝔫 : Lie g} (h : 𝔥 ≤ 𝔫.normalizer) : ∀ a ∈ rs 𝔥, ∀ z ∈ rs 𝔫, a * z - z * a ∈ rs 𝔫 := by
  intro a ha z hz
  refine rs_le_of_forall_toR_mem ((rs 𝔫).comap (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z)) (fun A hA => ?_) ha
  refine rs_le_of_forall_toR_mem ((rs 𝔫).comap (LinearMap.mulLeft ℝ (toR A) - LinearMap.mulRight ℝ (toR A)))
    (fun B hB => ?_) hz
  change toR A * toR B - toR B * toR A ∈ rs 𝔫
  rw [← toR_mul, ← toR_mul, ← toR_sub]
  exact toR_mem_rs_of_mem ((LieSubalgebra.mem_normalizer_iff _ A).1 (h hA) B hB)

theorem trace_mul_eq_zero_of_perfect_realSpan {𝔫 : Lie g}
    (h : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) (y : Mat g ℝ)
    (hy : ∀ z ∈ rs 𝔫, ∀ z' ∈ rs 𝔫, (y * (z * z' - z' * z)).trace = 0) : ∀ w ∈ rs 𝔫, (y * w).trace = 0 := by
  intro w hw
  refine rs_le_of_forall_toR_mem (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ y)) (fun A hA => ?_) hw
  change (y * toR A).trace = 0
  have hA' := h A hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hx
    rw [toR_sub, toR_mul, toR_mul]
    exact hy _ (toR_mem_rs_of_mem hA) _ (toR_mem_rs_of_mem hB)
  | zero => rw [toR_zero, Matrix.mul_zero, Matrix.trace_zero]
  | add x z _ _ hx hz => rw [toR_add, Matrix.mul_add, Matrix.trace_add, hx, hz, add_zero]
  | smul a x _ hx => rw [toR_smul, Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem bound (m N : ℕ) : (2 * ((4 * m + 1) * N ^ 2)) ^ m ≤ (N + 2) ^ ((8 * m + 4) * m) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ m
  have h1 : 8 * m + 2 ≤ (N + 2) ^ (8 * m + 2) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 N) _)
  have h2 : N ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right N 2) _
  calc 2 * ((4 * m + 1) * N ^ 2) = (8 * m + 2) * N ^ 2 := by ring
    _ ≤ (N + 2) ^ (8 * m + 2) * (N + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (N + 2) ^ (8 * m + 4) := by rw [← pow_add]

end IntegralMatrixEigenvalues

end SiegelZilberPink
