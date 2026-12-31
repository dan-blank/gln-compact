import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace BackgroundBlockBounds

open Finset KummerReductionSourceData DigitBackgroundSet

variable {K : Type} [Field K]

theorem exists_eq_of_mem_backgroundLetters {q : ℕ} {l : Fin 3 → ℕ} (h : l ∈ backgroundLetters q) :
    ∃ d, d < q ∧ (l = ![d, 0, q - 1] ∨ l = ![d, q - 1, 0] ∨ l = ![d, q - 1, q - 1]) := by
  unfold backgroundLetters at h
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at h
  obtain ⟨d, hd, h⟩ := h
  exact ⟨d, hd, h⟩

theorem apply_lt_of_mem_backgroundLetters {q : ℕ} {l : Fin 3 → ℕ} (h : l ∈ backgroundLetters q) : ∀ w, l w < q := by
  obtain ⟨d, hd, h⟩ := exists_eq_of_mem_backgroundLetters h
  intro w
  rcases h with rfl | rfl | rfl <;> fin_cases w <;> simp <;> omega

theorem zero_zero_pred_mem_backgroundLetters (q : ℕ) (hq : 1 < q) : (![0, 0, q - 1] : Fin 3 → ℕ) ∈ backgroundLetters q := by
  unfold backgroundLetters; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨0, by omega, Or.inl rfl⟩

theorem one_pred_zero_mem_backgroundLetters (q : ℕ) (hq : 1 < q) : (![1, q - 1, 0] : Fin 3 → ℕ) ∈ backgroundLetters q := by
  unfold backgroundLetters; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨1, by omega, Or.inr (Or.inl rfl)⟩

theorem zero_zero_pred_apply_ne_one_pred_zero_apply (q : ℕ) (hq : 1 < q) (w : Fin 3) :
    (![0, 0, q - 1] : Fin 3 → ℕ) w ≠ (![1, q - 1, 0] : Fin 3 → ℕ) w := by
  fin_cases w <;> simp <;> omega

end BackgroundBlockBounds
end G
end PadicSections
