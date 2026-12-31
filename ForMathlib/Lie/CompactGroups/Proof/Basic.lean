import ForMathlib.Lie.CompactGroups.Proof.Defs
import ForMathlib.Operators.QuantumControl.RankCondition
import Mathlib

open NormedSpace
open scoped Matrix

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "⟪" X ", " Y "⟫" => traceInner X Y

variable {n : Type*} [Fintype n]

theorem traceInner_apply (X Y : Matrix n n ℝ) : ⟪X, Y⟫ = (Xᵀ * Y).trace := rfl

theorem traceInner_comm (X Y : Matrix n n ℝ) : ⟪X, Y⟫ = ⟪Y, X⟫ := by
  rw [traceInner_apply, ← Matrix.trace_transpose, Matrix.transpose_mul]; rfl

theorem traceInner_self_nonneg (X : Matrix n n ℝ) : 0 ≤ ⟪X, X⟫ :=
  (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg

theorem traceInner_self_eq_zero {X : Matrix n n ℝ} : ⟪X, X⟫ = 0 ↔ X = 0 :=
  Matrix.trace_conjTranspose_mul_self_eq_zero_iff

theorem traceInner_self_pos {X : Matrix n n ℝ} (h : X ≠ 0) : 0 < ⟪X, X⟫ :=
  (traceInner_self_nonneg X).lt_of_ne' (mt traceInner_self_eq_zero.1 h)

theorem traceInner_transpose (X Y : Matrix n n ℝ) : ⟪Xᵀ, Yᵀ⟫ = ⟪X, Y⟫ := by
  rw [traceInner_comm, traceInner_apply, Matrix.trace_mul_comm]; rfl

private theorem traceInner_mul_left (A X Y : Matrix n n ℝ) : ⟪A * X, Y⟫ = ⟪X, Aᵀ * Y⟫ := by
  simp [traceInner_apply, Matrix.mul_assoc]

theorem traceInner_mul_right (A X Y : Matrix n n ℝ) : ⟪X * A, Y⟫ = ⟪X, Y * Aᵀ⟫ := by
  rw [traceInner_apply, traceInner_apply, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc]

theorem continuous_traceInner : Continuous fun p : Matrix n n ℝ × Matrix n n ℝ => ⟪p.1, p.2⟫ := by
  simp only [traceInner_apply]; fun_prop

theorem exists_projection (W : Submodule ℝ (Matrix n n ℝ)) : ∃ P : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ,
    (∀ X, P X ∈ W) ∧ (∀ X ∈ W, P X = X) ∧ ∀ X, ∀ Y ∈ W, ⟪Y, X - P X⟫ = 0 := by
  have refl : (traceInner (n := n)).IsRefl := fun X Y h => (traceInner_comm Y X).trans h
  have h := traceInner.isCompl_orthogonal_of_restrict_nondegenerate (W := W) refl
    ⟨fun X h => Subtype.ext (traceInner_self_eq_zero.1 (h X)), fun X h => Subtype.ext (traceInner_self_eq_zero.1 (h X))⟩
  exact ⟨W.projection _ h, Submodule.projection_apply_mem h, fun _ => Submodule.projection_apply_of_mem_left h,
    fun X => Submodule.sub_projection_mem h X⟩

variable [DecidableEq n] {𝔨 : LieSubalgebra ℝ (Matrix n n ℝ)}

theorem traceInner_lie {A : Matrix n n ℝ} (hA : Aᵀ = -A) (X Y : Matrix n n ℝ) : ⟪⁅A, X⁆, Y⟫ = -⟪X, ⁅A, Y⁆⟫ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, LinearMap.sub_apply, traceInner_mul_left, traceInner_mul_right, hA]
  simp [sub_eq_add_neg, add_comm]

theorem reachable_eq_closure :
    reachable (𝔨 : Set (Matrix n n ℝ)) = Submonoid.closure (exp '' (𝔨 : Set (Matrix n n ℝ))) :=
  congrArg Submonoid.closure (Set.ext fun _ => ⟨fun ⟨t, _, _, hX, e⟩ => ⟨_, 𝔨.smul_mem t hX, e.symm⟩,
    fun ⟨X, hX, e⟩ => ⟨1, zero_le_one, X, hX, by rw [one_smul, e]⟩⟩)

theorem inverse_eq_transpose {g : Matrix n n ℝ} (hg : g ∈ Matrix.orthogonalGroup n ℝ) : Ring.inverse g = gᵀ :=
  Ring.inverse_unit (Unitary.toUnits ⟨g, hg⟩)

open scoped Matrix.Norms.Operator in
theorem transpose_eq_neg {X : Matrix n n ℝ} (h : X ∈ lieAlgebraOf (Matrix.orthogonalGroup n ℝ)) : Xᵀ = -X := by
  have d := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  have d' := hasDerivAt_exp_smul_const (𝕂 := ℝ) Xᵀ 0
  have := (d'.fun_mul d).unique ((hasDerivAt_const 0 1).congr_of_eventuallyEq (.of_forall fun t =>
    (congrArg (· * _) (Matrix.exp_transpose (t • X))).trans ((Matrix.mem_orthogonalGroup_iff' n ℝ).1 (h t))))
  simpa [add_eq_zero_iff_eq_neg] using this

end Science.CompactGroups
