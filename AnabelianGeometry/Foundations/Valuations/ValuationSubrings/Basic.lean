import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Sections.PointsAtGoodReduction

noncomputable section

namespace PadicSections
namespace G
namespace ValuationSubringComap

open TowerReductionStatements PointFromGoodReduction Polynomial

theorem lt_one_iff {F : Type} [Field F] (V : ValuationSubring F) (x : F) :
    V.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ V) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h0 : V.valuation x ≠ 0 := by simpa using hx
    rw [← V.valuation_le_one_iff, map_inv₀]
    constructor
    · intro h; right; intro h'
      have := (inv_le_one₀ (zero_lt_iff.mpr h0)).mp h'
      exact absurd h (not_lt.mpr this)
    · rintro (h | h)
      · exact absurd h hx
      · by_contra h'
        exact h ((inv_le_one₀ (zero_lt_iff.mpr h0)).mpr (not_lt.mp h'))

theorem comap_lt_one {F T : Type} [Field F] [Field T] (f : F →+* T) (V : ValuationSubring T) (x : F) :
    (V.comap f).valuation x < 1 ↔ V.valuation (f x) < 1 := by
  rw [lt_one_iff, lt_one_iff, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem eq_one_iff {F : Type} [Field F] (V : ValuationSubring F) (x : F) :
    V.valuation x = 1 ↔ (x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V) := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀]
  constructor
  · intro h
    refine ⟨fun hx => by simp [hx] at h, by simp [h], by simp [h]⟩
  · rintro ⟨hx, h1, h2⟩
    have h0 : V.valuation x ≠ 0 := by simpa using hx
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr h0)).mp h2)

variable {K : Type} [Field K] {L : Type} [Field L] [Algebra (HE.Cl K) L]

end ValuationSubringComap
end G
end PadicSections
