import ForMathlib.Elimination.DegreeHeightBounds
import ForMathlib.LinearAlgebra.SmallEntries.Span
import ForMathlib.Field.Transcendence.Derivation
import ForMathlib.LinearAlgebra.PositiveForm.IntegralVectors
import ForMathlib.LinearAlgebra.SmallEntries.Product

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {Q Q' : Matrix ι ι ℝ} {C C' : ℝ} {σ : GrowthScale}
    {s : ℕ}
  {R : Matrix κ κ ℝ}

structure IsWeaklyReduced (C : ℝ) (Q : Matrix ι ι ℝ) : Prop where
  posSemidef : Q.PosSemidef
  abs_le : ∀ (m : ι → ℤ) i, |(Q *ᵥ (↑) ∘ m) i| ≤ C * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m)

namespace IsWeaklyReduced

theorem mono (hQ : Q.IsWeaklyReduced C) (le : C ≤ C') : Q.IsWeaklyReduced C' where
  posSemidef := hQ.posSemidef
  abs_le m i := (hQ.abs_le m i).trans
    (mul_le_mul_of_nonneg_right le (hQ.posSemidef.dotProduct_mulVec_nonneg _))

theorem add (hQ : Q.IsWeaklyReduced C) (hQ' : Q'.IsWeaklyReduced C) :
    (Q + Q').IsWeaklyReduced C where
  posSemidef := hQ.posSemidef.add hQ'.posSemidef
  abs_le m i := by
    grw [add_mulVec, Pi.add_apply, abs_add_le, hQ.abs_le, hQ'.abs_le, dotProduct_add, mul_add]

theorem abs_dotProduct_le (hQ : Q.IsWeaklyReduced C) {v : ι → ℝ} {a : ℝ} (hv : ∑ i, |v i| ≤ a)
    (m : ι → ℤ) : |v ⬝ᵥ Q *ᵥ (↑) ∘ m| ≤ a * C * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m) := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · simp
  have nonneg := (abs_nonneg _).trans (hQ.abs_le m i)
  grw [mul_assoc, ← hv, dotProduct, Finset.abs_sum_le_sum_abs, Finset.sum_mul]
  gcongr with i
  grw [abs_mul, hQ.abs_le]

variable [DecidableEq ι] {P : GL ι ℤ}

theorem eventually (hQ : Q.IsWeaklyReduced C) (posDef : Q.PosDef) (nonneg : 0 ≤ C) :
    ∀ᶠ Q' in nhds Q, Q'.PosSemidef → Q'.IsWeaklyReduced (4 * C) := by
  have := posDef.isUnit.invertible
  have rows : ∀ᶠ Q' in nhds Q, ∀ i, ∑ j, |(Q' * Q⁻¹) i j| ≤ 2 := Filter.eventually_all.2 fun i =>
    (Continuous.tendsto (by fun_prop) Q).eventually_le_const
      (by simp [Matrix.one_apply, apply_ite abs])
  filter_upwards [rows, posDef.eventually_le_two_mul] with Q' rows le posSemidef
  refine ⟨posSemidef, fun m i => ?_⟩
  set v : ι → ℝ := (↑) ∘ m
  calc |(Q' *ᵥ v) i| = |((Q' * Q⁻¹) *ᵥ Q *ᵥ v) i| := by simp
    _ ≤ 2 * C * (v ⬝ᵥ Q *ᵥ v) := hQ.abs_dotProduct_le (rows i) m
    _ ≤ 4 * C * (v ⬝ᵥ Q' *ᵥ v) := by linear_combination 2 * C * le v

omit [DecidableEq ι]

end IsWeaklyReduced

end Matrix
