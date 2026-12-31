import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.QuasimodularAlgebraicity
import AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.FiniteSystems

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PadicProModularity

open Classical Finset NumberField
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring IsMultiplicativeSystem sr)
open scoped Pointwise

def HasShiftsWithPrimesIn {F : Type} [Field F] (X : Ideal (𝓞 F) → Prop) : Prop :=
  ∃ M : ℕ, M ≠ 0 ∧ ∀ c d : 𝓞 F, c ≠ 0 → IsCoprime c d → (M : 𝓞 F) ∣ c → (M : 𝓞 F) ∣ d - 1 →
    ∃ y : 𝓞 F, ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → d + c * y ∈ 𝔭 → X 𝔭

end PadicProModularity
end G
end PadicSections
