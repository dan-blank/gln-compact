import GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Mixture

namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms
open scoped ENNReal

variable {𝔾 : Type} [Group 𝔾] {φ ψ : 𝔾 → ℝ≥0∞} {s t : ℝ≥0∞}

def InMean (φ : 𝔾 → ℝ≥0∞) (s : ℝ≥0∞) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (γ : I → 𝔾), ∀ g, ∑ i, φ (g * γ i) ≤ Fintype.card I * s

namespace InMean

theorem mono : InMean φ s → (∀ g, ψ g ≤ φ g) → s ≤ t → InMean ψ t := fun ⟨I, _, n, γ, h⟩ a b =>
  ⟨I, _, n, γ, fun g => (Finset.sum_le_sum fun _ _ => a _).trans ((h g).trans (mul_le_mul_right b _))⟩

theorem mul (c : ℝ≥0∞) : InMean φ s → InMean (c * φ ·) (c * s) := fun ⟨I, _, n, γ, h⟩ =>
  ⟨I, ‹_›, n, γ, fun g => by grw [← Finset.mul_sum, h, mul_left_comm]⟩

end InMean

end FormsAsCovers.Blur
