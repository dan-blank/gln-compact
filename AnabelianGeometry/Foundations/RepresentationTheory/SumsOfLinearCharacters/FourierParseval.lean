import Mathlib

namespace PadicSections.G.FreeT1Four

open Module

variable {P : Type} [CommGroup P] [Fintype P]

noncomputable instance fintypeTop : Fintype (⊤ : Subgroup P) := Fintype.ofFinite _

variable {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]

variable (σ₁ : P →* (V₁ →ₗ[ℂ] V₁)) (σ₂ : P →* (V₂ →ₗ[ℂ] V₂)) (th : P → ℂ)
  (hth : ∀ y, th y = LinearMap.trace ℂ V₁ (σ₁ y) - LinearMap.trace ℂ V₂ (σ₂ y))

end PadicSections.G.FreeT1Four
