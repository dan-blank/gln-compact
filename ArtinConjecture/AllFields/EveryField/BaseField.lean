import ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import ArtinConjecture.AllFields.Monodromy.Lemmas
namespace ArtinAllFields.EF.Setting
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {w : Place p} (D : Setting p)

theorem isStable_image (P : (Fin 3 → ℤˣ) → Prop) : IsStable D.F (D.B.place '' {g | P (D.sgn g)}) := by
  rintro x m _ ⟨g, h, rfl⟩
  exact ⟨g * x⁻¹, by simpa [D.sgn_F x m] using h, by simp [D.B.place_mul]⟩
theorem isStable_V : IsStable D.F D.V := D.isStable_image (· = 1)
end ArtinAllFields.EF.Setting
