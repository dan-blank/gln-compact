import GaussianModel.Ramanujan.Automorphic.BoundedForms.ConvolutionGrowth
import GaussianModel.Ramanujan.Automorphic.Volume.Reduction

noncomputable section
namespace RamanujanBound.Cusp.Bounded
open NumberField MeasureTheory Measure GaussianFoundations.Ideles RamanujanBound.Statement Matrix Topology Filter Function Real
open scoped Pointwise Classical
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {φ : GA n E → ℂ} {α : Fin n → ℂ} {s : ℝ} {C : Set (GA n E)}

theorem entry_bound (cpt : IsCompact C) : ∃ B, ∀ t u γ, ∀ c ∈ C, global γ = torus E t * c * (torus E u)⁻¹ → ∀ i j, γ i j ≠ 0 → u j ≤ t i + B := by
  obtain ⟨M, ne, B, p, h⟩ := exists_scale (isCompact_iUnion fun p : Fin n × Fin n => cpt.image (Units.continuous_val.matrix_elem p.1 p.2)) one_ne_zero
  refine ⟨log (B * M), fun t u γ c m e i j z => not_lt.1 fun l => mul_ne_zero z (Nat.cast_ne_zero.2 ne) ?_⟩
  have k := h (c i j) (Set.mem_iUnion.2 ⟨(i, j), c, m, rfl⟩) _ _ (dilate_mul_mem (natCast_mem_small M) (t i - u j))
  have : algebraMap E _ (γ i j * M) = c i j * (dilate E (t i - u j) * M) := by
    rw [map_mul, map_natCast, ← GeneralLinearGroup.map_apply, e]
    simp only [← torus_neg, Units.val_mul, coe_torus, mul_diagonal, diagonal_mul, sub_eq_add_neg, dilate_add, Pi.neg_apply]; ring
  rw [small_one, ← this] at k
  refine eq_zero_of_mem_cube k ?_
  rw [← mul_assoc, ← exp_log (show 0 < B * M by positivity), ← exp_add, exp_lt_one_iff]; linarith

theorem spread_bound (cpt : IsCompact C) : ∃ B, ∀ t u γ, ∀ c ∈ C, global γ = torus E t * c * (torus E u)⁻¹ → spread u ≤ spread t + B := by
  obtain ⟨A, a⟩ := entry_bound cpt
  obtain ⟨B, b⟩ := entry_bound cpt.inv
  refine ⟨|A + B|, fun t u γ c m e => spread_le (add_nonneg spread_nonneg (abs_nonneg _)) fun i j => ?_⟩
  obtain ⟨k, p⟩ := not_forall.1 (mt (det_eq_zero_of_column_eq_zero i) γ.det_ne_zero)
  obtain ⟨l, q⟩ := not_forall.1 (mt (det_eq_zero_of_row_eq_zero j) γ⁻¹.det_ne_zero)
  linarith [a t u γ c m e k i p, b u t γ⁻¹ c⁻¹ (Set.inv_mem_inv.2 m) (by rw [map_inv, e]; group) j l q, le_abs_self (A + B),
    le_of_abs_le (abs_le_spread t k l)]

end RamanujanBound.Cusp.Bounded
