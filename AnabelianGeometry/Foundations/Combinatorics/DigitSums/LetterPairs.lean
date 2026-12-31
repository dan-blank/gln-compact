import AnabelianGeometry.Foundations.Combinatorics.DigitSums.Defs

noncomputable section

namespace PadicSections
namespace G
namespace DigitNearestInteger

open Finset

private def pb (q : ℕ) : Fin 3 → (Fin 3 → ℤ) :=
  ![![0, 0, (q : ℤ) - 1], ![0, 0, (q : ℤ) - 1], ![0, (q : ℤ) - 1, 0]]

private lemma mem_zero (q : ℕ) (hq : 2 ≤ q) (u v : ℤ)
    (h : ![(0 : ℤ), u, v] ∈ ({![(0 : ℤ), 0, (q : ℤ) - 1], ![(0 : ℤ), (q : ℤ) - 1, 0],
      ![(0 : ℤ), (q : ℤ) - 1, (q : ℤ) - 1]} : Finset (Fin 3 → ℤ))) :
    ![(0 : ℤ), u, v] ∈ bg q := by
  simp only [bg, mem_biUnion, mem_range]
  exact ⟨0, by omega, by simpa using h⟩

private lemma mem_top (q : ℕ) (hq : 2 ≤ q) : ![(q : ℤ) - 1, 0, (q : ℤ) - 1] ∈ bg q := by
  simp only [bg, mem_biUnion, mem_range]
  refine ⟨q - 1, by omega, ?_⟩
  have : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  rw [this]; simp

private lemma card_pos (q : ℕ) (hq : 2 ≤ q) : 0 < (bg q).card :=
  Finset.card_pos.mpr ⟨_, mem_top q hq⟩

end DigitNearestInteger
end G
end PadicSections
