import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.Part03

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

def Sk : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L],
  HasShiftsWithPrimesIn fun 𝔭 : Ideal (𝓞 F) => ∃ 𝔓 : Ideal (𝓞 L), 𝔓.IsMaximal ∧ 𝔓.comap (algebraMap (𝓞 F) (𝓞 L)) = 𝔭 ∧
    ∀ σ : L ≃ₐ[F] L, (∀ z z' : 𝓞 L, (z' : L) = σ (z : L) → z ∈ 𝔓 → z' ∈ 𝔓) → σ = 1

end PadicProModularity
end G
end PadicSections
