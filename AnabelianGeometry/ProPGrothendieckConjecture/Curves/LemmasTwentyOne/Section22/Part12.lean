import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open Polynomial Finset
variable {K F : Type} [Field K] [CommRing F] [Algebra K F] {r : ℕ} (O : Subring K) (x y : F) (γ : Fin r → F)
def shL : Prop := (∀ i j, i ≠ j → ∃ a : Fin 4 → K, (∀ t, a t ∈ O) ∧ γ i * γ j = x + a 0 • γ i + a 1 • γ j + a 2 • 1) ∧ (∀ i, ∃ a : Fin 4 → K, (∀ t, a t ∈ O) ∧ γ i * x = y + a 0 • x + a 1 • γ i + a 2 • 1) ∧
  (∀ i, ∃ a : Fin 4 → K, (∀ t, a t ∈ O) ∧ γ i * y = x ^ 2 + a 0 • y + a 1 • x + a 2 • γ i + a 3 • 1) ∧ ∃ a : Fin 4 → K, (∀ t, a t ∈ O) ∧ y * y = x ^ 3 + a 0 • x ^ 2 + a 1 • x + a 2 • 1
variable {O x y γ} {q q' : ℕ} {n n' : Fin r → ℕ}
end ProPGrothendieck.CurveTowers.U.V
