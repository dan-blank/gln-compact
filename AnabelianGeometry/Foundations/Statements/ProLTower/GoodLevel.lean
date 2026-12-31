import Mathlib
import AnabelianGeometry.Foundations.Statements.OrbifoldLevels.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ProLTower

section
variable (l : ℕ) [Fact l.Prime] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ψ : H ≃ₜ* H) (Q : ℕ) (b : Subgroup H → H → H → ℤ_[l])
def IsContinuousCharacterOn₂ {M : Type} [AddCommGroup M] [TopologicalSpace M] (V : Subgroup H) (χ : H → M) : Prop :=
  ContinuousOn χ (V : Set H) ∧ ∀ g ∈ V, ∀ g' ∈ V, χ (g * g') = χ g + χ g'
def Tr (V V' : Subgroup H) (B : Finset H) : Prop := (∀ c ∈ B, c ∈ V) ∧ ∀ g ∈ V, ∃! c, c ∈ B ∧ c⁻¹ * g ∈ V'
variable (H) in
def CentralLiftsOnNonOpenSubgroups : Prop := ∀ Γ : Subgroup H, IsClosed (Γ : Set H) → ¬ IsOpen (Γ : Set H) → ∀ (P P' : Type) [Group P] [Group P'] [Finite P'] (e : P' →* P) (f : Γ →* P),
  IsPGroup l P' → Function.Surjective e → e.ker ≤ Subgroup.center P' → Nat.card e.ker = l →
  IsOpen (f.ker : Set Γ) → ∃ f' : Γ →* P', IsOpen (f'.ker : Set Γ) ∧ e.comp f' = f
end
end ProLTower
end G
end PadicSections
