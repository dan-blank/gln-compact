import Mathlib

noncomputable section
namespace Automorphic.Family
open Finset MeasureTheory Filter Topology
open Complex (I)
open scoped ContDiff FourierTransform SchwartzMap
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {K U : Set E}

theorem exists_cutoff [FiniteDimensional ℝ E] (k : IsCompact K) (o : IsOpen U) (sub : K ⊆ U) {f : E → V} (h : ∀ u ∈ U, ContDiffAt ℝ ∞ f u) :
    ∃ W : E → V, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ U ∧ ∀ u ∈ K, W u = f u := by
  obtain ⟨L, l, a, b⟩ := exists_compact_between k o sub
  obtain ⟨ρ, c, -, s, e⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior k.isClosed a
  have t : tsupport (fun u => ρ u • f u) ⊆ L := (tsupport_smul_subset_left ..).trans (closure_minimal (s ▸ interior_subset) l.isClosed)
  refine ⟨_, contDiff_iff_contDiffAt.2 fun u => ?_, l.of_isClosed_subset (isClosed_tsupport _) t, t.trans b, fun u m => by simp [(e u).1 m]⟩
  by_cases m : u ∈ U
  exacts [c.contDiffAt.smul (h u m), contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 fun h => m (b (t h)))]

theorem eventually_deriv_le {f : E → V} (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (N : ℕ) :
    ∀ᶠ C in atTop, ∀ i ≤ N, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ C := by
  obtain ⟨C, -, h⟩ := k.exists_bound_iteratedFDeriv c N
  exact (eventually_ge_atTop C).mono fun D l i m u => (h i m u).trans l

theorem deriv_mul_le {f g : E → ℂ} (c : ContDiff ℝ ∞ f) (d : ContDiff ℝ ∞ g) {N : ℕ} {u : E} {A C : ℝ} (a : ∀ i ≤ N, ‖iteratedFDeriv ℝ i f u‖ ≤ A)
    (b : ∀ i ≤ N, ‖iteratedFDeriv ℝ i g u‖ ≤ C) (i) (h : i ≤ N) : ‖iteratedFDeriv ℝ i (fun u => f u * g u) u‖ ≤ 2 ^ N * A * C := by
  have := (norm_nonneg _).trans (a i h)
  have := (norm_nonneg _).trans (b i h)
  calc _ ≤ ∑ j ∈ range (i + 1), i.choose j * A * C := (norm_iteratedFDeriv_mul_le c d u (mod_cast le_top)).trans
        (sum_le_sum fun j m => by grw [a j (by grind), b _ (by omega)])
    _ ≤ _ := by rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; gcongr; simp

variable (E) [FiniteDimensional ℝ E]

end Automorphic.Family
