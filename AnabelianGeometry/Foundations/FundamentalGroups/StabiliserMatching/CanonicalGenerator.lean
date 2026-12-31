import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.ClosureIsomorphism
import AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.RestrictionTransitivity
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Existence
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Monotonicity
import AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorTransport₂

open B FrattiniFrame TowerRestriction

theorem const_eq {k F : Type} [Field k] [Field F] (φ : k →+* F) (W : ValuationSubring F)
    (hk : ∀ c, φ c ∈ W) (c1 c2 : k) (h : W.valuation (φ c1 - φ c2) < 1) : c1 = c2 := by
  by_contra hne
  have hd : c1 - c2 ≠ 0 := sub_ne_zero.2 hne
  rw [← map_sub] at h
  have hu : IsUnit (⟨φ (c1 - c2), hk _⟩ : W) := by
    refine ⟨⟨⟨φ (c1 - c2), hk _⟩, ⟨φ (c1 - c2)⁻¹, hk _⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      show φ (c1 - c2) * φ (c1 - c2)⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hd, map_one]
    · apply Subtype.ext
      show φ (c1 - c2)⁻¹ * φ (c1 - c2) = 1
      rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  have := (W.valuation_eq_one_iff _).1 hu
  exact absurd this (ne_of_lt h)

theorem val_le_iff {F F' : Type} [Field F] [Field F'] (f : F ≃+* F') (V : ValuationSubring F)
    (V' : ValuationSubring F') (hV : ∀ x, x ∈ V ↔ f x ∈ V') (a b : F) :
    V.valuation a ≤ V.valuation b ↔ V'.valuation (f a) ≤ V'.valuation (f b) := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact ⟨fun h => by rw [h, map_zero], fun h => f.injective (by rw [h, map_zero])⟩
  · have hb' : f b ≠ 0 := fun h => hb (f.injective (by rw [h, map_zero]))
    have key : ∀ {E : Type} [Field E] (U : ValuationSubring E) (a b : E), b ≠ 0 →
        (U.valuation a ≤ U.valuation b ↔ a / b ∈ U) := by
      intro E _ U a b hb
      rw [← U.valuation_le_one_iff, map_div₀, div_le_one₀ ((U.valuation).pos_iff.2 hb)]
    rw [key V a b hb, key V' _ _ hb', hV, map_div₀]

end CanonicalGeneratorTransport₂
end G
end PadicSections
