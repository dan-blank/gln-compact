import AbelianVarieties.PadicPeriodBound.JetGap.DeRhamLine

open Matrix Polynomial

noncomputable section
namespace MumfordTateTateForms.T
open MumfordTateTateForms.Q
variable {K : IntermediateField ℚ ℂ} {n : ℕ} (Δ : Cusped K n)
variable {J : Type} [Fintype J] (j : J → ℕ)
def Gap : Prop := All fun {K n} Δ l _ => ∃ A : ℝ, ∀ (J : Type) [Fintype J] (j : J → ℕ) (u : Idx n j → ℤ),
  Δ.Within j l Set.univ u (Submodule.span ℚ {fun x => (u x : ℚ)}) → ∀ R : ℝ, ∃ (I : ℕ) (ρ₀ : ℝ), ∀ ρ ≥ ρ₀, ∃ i < I,
    ∀ a : Idx n j → ℂ, (∀ x, a x ∈ K ∧ IsIntegral ℤ (a x) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ (a x)‖ ≤ Real.exp (2 ^ i * ρ)) →
      ‖deRhamFrameForm Δ j (fun x => u x) ⬝ᵥ a‖ ≤ Real.exp (-A * (2 ^ i * ρ)) → ‖deRhamFrameForm Δ j (fun x => u x) ⬝ᵥ a‖ ≤ Real.exp (-R * (2 ^ i * ρ))
end MumfordTateTateForms.T
