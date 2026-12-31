import AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.Newton
import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Part06

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (V : PadicSections.B.HPlace K F)

theorem qPw_exists_small : ∃ a : F, a ≠ 0 ∧ V.1.valuation a < 1 := by
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ V.1 := by
    by_contra h; push_neg at h; exact V.2.2 (eq_top_iff.2 fun a _ => h a)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  refine ⟨a⁻¹, inv_ne_zero ha0, ?_⟩
  have h1 : 1 < V.1.valuation a := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact ha
  rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1

theorem qPw_unif_ne_zero {u : F} (hu : PadicSections.B.IsUnif V u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨a, ha0, ha⟩ := qPw_exists_small V
  have := hu.2 a ha
  rw [map_zero, le_zero_iff, Valuation.zero_iff] at this
  exact ha0 this

theorem qPw_unif_val_ne_zero {u : F} (hu : PadicSections.B.IsUnif V u) : V.1.valuation u ≠ 0 := by
  rw [Ne, Valuation.zero_iff]; exact qPw_unif_ne_zero V hu

end

end FrobeniusSlopes
end G
end PadicSections
