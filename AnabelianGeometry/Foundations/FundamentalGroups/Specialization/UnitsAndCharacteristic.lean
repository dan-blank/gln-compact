import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace HR

section Cmp
variable {M₁ M₂ : Type} [Field M₁] [Field M₂] (f : M₁ →+* M₂) (w : ValuationSubring M₂)

theorem comap_valuation_le_iff₂ (a b : M₁) :
    (w.comap f).valuation a ≤ (w.comap f).valuation b ↔ w.valuation (f a) ≤ w.valuation (f b) := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    constructor
    · rintro rfl; simp
    · intro h; exact (map_eq_zero f).1 h
  have hfb : f b ≠ 0 := (map_ne_zero f).2 hb
  have h1 : (w.comap f).valuation a ≤ (w.comap f).valuation b ↔ a / b ∈ w.comap f := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]
  have h2 : w.valuation (f a) ≤ w.valuation (f b) ↔ f a / f b ∈ w := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hfb))]
  rw [h1, h2, ValuationSubring.mem_comap, map_div₀]

theorem comap_valuation_lt_one_iff₉ (a : M₁) : (w.comap f).valuation a < 1 ↔ w.valuation (f a) < 1 := by
  have := comap_valuation_le_iff₂ f w 1 a
  rw [map_one, map_one, map_one] at this
  rw [← not_le, ← not_le, this]

end Cmp

end HR
end G
end PadicSections
