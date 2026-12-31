import ForMathlib.Analysis.SumBounds
import ForMathlib.Elimination.Root.Basic
import ForMathlib.Elimination.DegreeHeightBounds
import ForMathlib.Valuation.Place.Chevalley
import ForMathlib.Height.Combination
import ForMathlib.LinearAlgebra.Integral.IntegerMatrix
import ForMathlib.LinearAlgebra.SmallEntries.EntryBound
import ForMathlib.LinearAlgebra.PositiveForm.Basic
import ForMathlib.LinearAlgebra.Spectrum.Semisimple
import ForMathlib.LinearAlgebra.BaseChange.MatrixSpan
import ForMathlib.Derivation.Unramified
import ForMathlib.LinearAlgebra.SmallEntries.Product
later_mathlib

open Matrix Real

variable {ι : Type*} [Fintype ι]

theorem Real.exists_summable_gaussian_translate_le {s : ℝ} (hs : 0 < s) (c R : ℝ) :
    ∃ b : (ι → ℤ) → ℝ, Summable b ∧
      ∑' n, b n ≤ (exp ((c + s) ^ 2 / (4 * s) + s * R) * (1 + 2 / s)) ^ Fintype.card ι ∧
      ∀ (n : ι → ℤ) (x : ι → ℝ), ‖x‖ ≤ R →
        exp (c * ∑ i, |x i + n i| - π * s * ∑ i, (x i + n i) ^ 2) ≤ b n := by
  set A := (c + s) ^ 2 / (4 * s)
  have parabola (u : ℝ) : c * |u| - π * s * u ^ 2 ≤ A - s * |u| := by
    grw [le_sub_iff_add_le, le_div_iff₀ (by positivity), ← sq_abs u, ← two_le_pi]
    linarith [sq_nonneg (2 * s * |u| - (c + s)), sq_nonneg (s * |u|)]
  let f (k : ℤ) := exp (A + s * R) * exp (-s) ^ k.natAbs
  have sum_le (t) : ∑ k ∈ t, f k ≤ exp (A + s * R) * (1 + 2 / s) := by
    grw [← Finset.mul_sum, sum_exp_neg_pow_natAbs_le hs]
  have nonneg (k) : 0 ≤ f k := by positivity
  have product := RCLike.hasSum_pi_prod fun _ : ι => (summable_of_sum_le nonneg sum_le).hasSum
  refine ⟨_, product.summable, ?_, fun n x hx => ?_⟩
  · grw [product.tsum_eq, Finset.prod_const, Real.tsum_le_of_sum_le nonneg sum_le, Finset.card_univ]
  simp only [f, Finset.mul_sum, ← Finset.sum_sub_distrib, exp_sum, ← exp_nat_mul, ← exp_add]
  gcongr with i
  have triangle : ((n i).natAbs : ℝ) ≤ |x i + n i| + R := by
    grw [← hx, ← norm_le_pi_norm x i]
    simpa using abs_sub (x i + n i) (x i)
  linear_combination parabola (x i + n i) + s * triangle

open Complex MeasureTheory

variable [DecidableEq ι]

theorem Matrix.integral_comp_mulVec {𝕜 : Type*} [RCLike 𝕜] {P : Matrix ι ι ℝ} (det_ne : P.det ≠ 0)
    {f : (ι → ℝ) → 𝕜} (hf : Continuous f) : ∫ u, f (P *ᵥ u) = |P.det⁻¹| • ∫ v, f v :=
  calc _ = ∫ v, f v ∂volume.map (toLin' P) :=
        (integral_map (by fun_prop) hf.aestronglyMeasurable).symm
    _ = _ := by simp [Real.map_matrix_volume_pi_eq_smul_volume_pi det_ne]
