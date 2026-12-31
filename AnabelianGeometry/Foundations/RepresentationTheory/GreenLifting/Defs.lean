import Mathlib

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

def IsVirtualCharacter₂ {G : Type} [Group G] (φ : G → ℂ) : Prop :=
  ∃ (a b : ℕ) (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin a) ℂ)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin b) ℂ),
    ∀ g, φ g = ((ρ₁ g).1 : Matrix (Fin a) (Fin a) ℂ).trace - ((ρ₂ g).1 : Matrix (Fin b) (Fin b) ℂ).trace

noncomputable def inducedClassFunction₂ {G : Type} [Group G] [Finite G] (H : Subgroup G) (φ : H → ℂ) (g : G) : ℂ := by
  classical
  haveI := Fintype.ofFinite G
  exact (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then φ ⟨_, h⟩ else 0

end GreenBrauerCharacters
end G
end PadicSections
