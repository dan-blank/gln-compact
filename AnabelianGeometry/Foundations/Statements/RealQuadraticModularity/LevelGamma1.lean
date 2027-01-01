import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.HilbertModularity.NarrowClassRepresentatives
import AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.CharacteristicTwoClosure
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField

def G1 (W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] (𝔱 : Ideal (𝓞 (Fx W'))) (M : ℕ)
    (γ : Matrix (Fin 2) (Fin 2) (Fx W')) : Prop :=
  (∃ a d : 𝓞 (Fx W'), γ 0 0 = (a : Fx W') ∧ γ 1 1 = (d : Fx W') ∧ (M : 𝓞 (Fx W')) ∣ d - 1) ∧
    γ 0 1 ∈ HilbertQuasimodularForms.dual 𝔱 ∧ (∀ ξ ∈ HilbertQuasimodularForms.dual 𝔱, ∃ y : 𝓞 (Fx W'), γ 1 0 * ξ = (M : Fx W') * (y : Fx W')) ∧
    ∃ ε : (𝓞 (Fx W'))ˣ, HilbertQuasimodularForms.Pos (ε : 𝓞 (Fx W')) ∧ γ.det = ((ε : 𝓞 (Fx W')) : Fx W')

def IsGamma1CuspidalTuple (W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] (N : ℕ) (x : Ideal (𝓞 (Fx W')) → Qb) : Prop :=
  N ≠ 0 ∧ 4 ∣ N ∧ IsMultiplicativeSystem W' N x ∧ ∃ (M : ℕ) (𝒜 : Finset (Ideal (𝓞 (Fx W')))), M ≠ 0 ∧ IsNarrowClassRepresentatives W' 𝒜 ∧
    ∀ 𝔱 ∈ 𝒜, let h := HilbertQuasimodularForms.ev (sr W' x 0 𝔱 1)
      DifferentiableOn ℂ h (HilbertQuasimodularForms.UpperHalfPlaneProduct (Fx W')) ∧ (∃ B : ℝ, ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct (Fx W'), HilbertQuasimodularForms.ph (fun _ => 2) h z ≤ B) ∧
      ∀ γ, G1 W' 𝔱 M γ → ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct (Fx W'),
        h (HilbertQuasimodularForms.mobiusMatrixAction γ z) = (∏ τ : HilbertQuasimodularForms.T (Fx W'), HilbertQuasimodularForms.jM γ z τ ^ 2 / ((τ γ.det : ℝ) : ℂ)) * h z

end RealQuadraticModularity
end G
end PadicSections
