import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PlaceRestriction

noncomputable section
namespace ProPGrothendieck.MarkedLine
open Polynomial IntermediateField LaurentSeries
open scoped PowerSeries
theorem map_eq_zero_iff_of_mul_eq_pow_mul_add {A B F : Type} [CommRing A] [CommRing B] [Field F] {φ : A →+* B} {α : A →+* F} {g τ P u v r : A} {k : ℕ} (n : ∀ v, φ v ≠ 0 → α v ≠ 0) (g0 : α g = 0) (t : α τ ≠ 0)
    (o : φ v ≠ 0) (z : u = 0 ∨ φ u ≠ 0) (e : v * P = τ ^ k * u + g * r) : α P = 0 ↔ u = 0 := by
  replace e := congrArg α e
  exact ⟨fun a => z.resolve_right fun b => by simp [a, g0, t, n _ b] at e, by rintro rfl; simpa [g0, n _ o] using e⟩
end ProPGrothendieck.MarkedLine
