import AbelianVarieties.MumfordTate.TateForms.NumberFields.PlacesFrobenius.Defs

open Matrix Polynomial

noncomputable section
namespace MumfordTateTateForms.T
open MumfordTateTateForms.Q
variable {K : IntermediateField ℚ ℂ} {n : ℕ} (Δ : Cusped K n)
variable {J : Type} [Fintype J] (j : J → ℕ)
def deRhamFrameForm (w : Idx n j → ℂ) : Idx n j → ℂ := MumfordTateTateForms.tensorPowerAction j Δ.Ω⁻¹ᵀ w
def Kills (F : Fil K n) (w : Idx n j → ℂ) (i : J) (b : ℕ) : Prop :=
  ∀ s : Fin (j i) → Fin n, b ≤ ∑ t, F.h (s t) → MumfordTateTateForms.tensorPowerAction j F.βᵀ (deRhamFrameForm Δ j w) ⟨i, s⟩ = 0

def Eigen : Prop := All fun {_ n} Δ _ _ => ∀ p : ∀ {v q C}, Phi Δ v q C → Prop, Crys Δ p → ∀ (J : Type) [Fintype J] (j : J → ℕ)
  (u : Idx n j → ℤ) (c : ℂ), (∀ x, IsAlgebraic ℚ (c * deRhamFrameForm Δ j (fun x => u x) x)) → ∀ e q₀, ∃ q v C, ∃ φ : Phi Δ v q C, q₀ < q ∧
    Over q v ∧ p φ ∧ ∀ σ, Frob q v σ → ∀ θ η, θ = c • deRhamFrameForm Δ j (fun x => u x) → η = MumfordTateTateForms.tensorPowerAction j (φ.φ.top e)ᵀ θ →
      ∀ x y, v (η x * σ (θ y) - η y * σ (θ x)) ≤ (q : ℝ)⁻¹ ^ e
end MumfordTateTateForms.T
