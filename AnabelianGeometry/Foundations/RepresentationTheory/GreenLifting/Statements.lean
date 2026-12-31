import Mathlib
import AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Defs

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

def VirtualCharactersFormRing : Prop :=
  ∀ (G : Type) [Group G], IsVirtualCharacter₂ (fun _ : G => (1 : ℂ)) ∧
    (∀ φ ψ : G → ℂ, IsVirtualCharacter₂ φ → IsVirtualCharacter₂ ψ → IsVirtualCharacter₂ (φ + ψ) ∧ IsVirtualCharacter₂ (φ * ψ)) ∧
    (∀ φ : G → ℂ, IsVirtualCharacter₂ φ → IsVirtualCharacter₂ (-φ))

def InductionPreservesVirtualCharacters : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (φ : H → ℂ), IsVirtualCharacter₂ φ → IsVirtualCharacter₂ (inducedClassFunction₂ H φ)

def FrobeniusInductionFormula : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (θ : G → ℂ) (φ : H → ℂ),
    (∀ x g : G, θ (x * g * x⁻¹) = θ g) →
    ∀ g, inducedClassFunction₂ H (fun h => θ h * φ h) g = θ g * inducedClassFunction₂ H φ g

def BrauerInductionNilpotent : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ∃ (n : ℕ) (E : Fin n → Subgroup G) (φ : (i : Fin n) → E i → ℂ),
    (∀ i, Group.IsNilpotent (E i)) ∧ (∀ i, IsVirtualCharacter₂ (φ i)) ∧ ∀ g, ∑ i, inducedClassFunction₂ (E i) (φ i) g = 1

def L1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Type) [Group G] [Finite G] (m : ℕ) (t : k → ℂ)
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k), Good (Nat.card G) t → m ≤ 1 → IsVirtualCharacter₂ (tf t U)

def Green : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (G : Type) [Group G] [Finite G] (m : ℕ) (U : G →* Matrix.GeneralLinearGroup (Fin m) k)
    (te : kˣ →* ℂˣ), IsVirtualCharacter₂ (tf (teF te) U)

end GreenBrauerCharacters
end G
end PadicSections
