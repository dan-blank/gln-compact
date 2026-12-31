import ForMathlib.Elimination.DegreeHeightBounds
import ForMathlib.GeometryOfNumbers.SmallKernel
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

theorem smul (hQ : Q.IsWeaklyReduced C) {c : ℝ} (hc : 0 ≤ c) : (c • Q).IsWeaklyReduced C where
  posSemidef := hQ.posSemidef.smul hc
  abs_le m i := by
    grw [smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, hQ.abs_le,
      dotProduct_smul, smul_eq_mul, mul_left_comm]

theorem abs_dotProduct_le (hQ : Q.IsWeaklyReduced C) {v : ι → ℝ} {a : ℝ} (hv : ∑ i, |v i| ≤ a)
    (m : ι → ℤ) : |v ⬝ᵥ Q *ᵥ (↑) ∘ m| ≤ a * C * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m) := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · simp
  have nonneg := (abs_nonneg _).trans (hQ.abs_le m i)
  grw [mul_assoc, ← hv, dotProduct, Finset.abs_sum_le_sum_abs, Finset.sum_mul]
  gcongr with i
  grw [abs_mul, hQ.abs_le]

theorem diagonal [DecidableEq ι] {d : ι → ℝ} (nonneg : ∀ i, 0 ≤ d i) :
    (diagonal d).IsWeaklyReduced 1 := by
  refine ⟨.diagonal nonneg, fun m i => ?_⟩
  simp only [dotProduct, mulVec_diagonal, mul_left_comm _ (d _), ← sq, one_mul, abs_mul]
  grw [← Finset.single_le_sum (fun j _ => by positivity [nonneg j]) (Finset.mem_univ i),
    abs_of_nonneg (nonneg i), Function.comp_apply, Int.abs_cast_le_sq]
  exact nonneg i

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
