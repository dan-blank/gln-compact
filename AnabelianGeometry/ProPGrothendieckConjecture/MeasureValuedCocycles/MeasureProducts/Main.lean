import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
section
variable {P : Type} [Group P] [TopologicalSpace P] {R R' : Type} [AddCommGroup R] [AddCommGroup R']

omit [TopologicalSpace P] in
theorem iteratedDifference_map₂ (θ : R →+ R') (l : List P) (Φ : P → R) (g : P) : IteratedDifference₃ l (fun a => θ (Φ a)) g = θ (IteratedDifference₃ l Φ g) := by
  induction l generalizing g with
  | nil => rfl
  | cons k l ih =>
    change IteratedDifference₃ l _ (g * k) - IteratedDifference₃ l _ g = θ (IteratedDifference₃ l Φ (g * k) - IteratedDifference₃ l Φ g)
    rw [ih, ih, map_sub]

omit [TopologicalSpace P] in
theorem iteratedDifference_add₅ (l : List P) (Φ Ψ : P → R) (g : P) : IteratedDifference₃ l (fun a => Φ a + Ψ a) g = IteratedDifference₃ l Φ g + IteratedDifference₃ l Ψ g := by
  induction l generalizing g with
  | nil => rfl
  | cons k l ih =>
    change IteratedDifference₃ l _ (g * k) - IteratedDifference₃ l _ g = (IteratedDifference₃ l Φ (g * k) - IteratedDifference₃ l Φ g) + (IteratedDifference₃ l Ψ (g * k) - IteratedDifference₃ l Ψ g)
    rw [ih, ih]; abel

omit [TopologicalSpace P] in
theorem iteratedDifference_sub₇ (l : List P) (Φ Ψ : P → R) (g : P) : IteratedDifference₃ l (fun a => Φ a - Ψ a) g = IteratedDifference₃ l Φ g - IteratedDifference₃ l Ψ g := by
  induction l generalizing g with
  | nil => rfl
  | cons k l ih =>
    change IteratedDifference₃ l _ (g * k) - IteratedDifference₃ l _ g = (IteratedDifference₃ l Φ (g * k) - IteratedDifference₃ l Φ g) - (IteratedDifference₃ l Ψ (g * k) - IteratedDifference₃ l Ψ g)
    rw [ih, ih]; abel

theorem Dg_map₂ {N : Subgroup P} {j : ℕ} (θ : R →+ R') {Φ : P → R} (h : IsDegreeBelow N j Φ) : IsDegreeBelow N j fun a => θ (Φ a) :=
  ⟨h.1.comp θ, fun l hl hN g hg => by rw [iteratedDifference_map₂, h.2 l hl hN g hg, map_zero]⟩

theorem Dg_add₃ {N : Subgroup P} {j : ℕ} {Φ Ψ : P → R} (h : IsDegreeBelow N j Φ) (h' : IsDegreeBelow N j Ψ) : IsDegreeBelow N j fun a => Φ a + Ψ a :=
  ⟨h.1.add h'.1, fun l hl hN g hg => by rw [iteratedDifference_add₅, h.2 l hl hN g hg, h'.2 l hl hN g hg, add_zero]⟩

theorem Dg_sub₂ {N : Subgroup P} {j : ℕ} {Φ Ψ : P → R} (h : IsDegreeBelow N j Φ) (h' : IsDegreeBelow N j Ψ) : IsDegreeBelow N j fun a => Φ a - Ψ a :=
  ⟨h.1.sub h'.1, fun l hl hN g hg => by rw [iteratedDifference_sub₇, h.2 l hl hN g hg, h'.2 l hl hN g hg, sub_zero]⟩
end

end ProPGrothendieck.MeasureValuedCocycles
