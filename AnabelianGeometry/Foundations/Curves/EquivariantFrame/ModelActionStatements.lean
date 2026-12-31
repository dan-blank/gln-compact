import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsCompatibleModelAction {K k : Type} [Field K] [Field k] [Algebra K k] {𝒯 : T2 K k} {Ω : Type} [Field Ω]
    [Algebra k Ω] {l : ℕ} [Fact l.Prime] {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N)
    (ρ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)) : Prop :=
  ∀ (g : ↥(Sab 𝒯.d 𝒯.ρ' ∅)) (z z₁ : 𝓕.Z), (z₁ : 𝒯.T) = 𝒯.ρ g z → ρ g (𝓕.Zm.j z) = 𝓕.Zm.j z₁

end PadicSections.G.Mv
