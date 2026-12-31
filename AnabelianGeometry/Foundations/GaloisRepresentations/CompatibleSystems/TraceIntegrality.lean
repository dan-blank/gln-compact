import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.ElementsOfGivenNorm

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleSystemConstruction

open Classical NumberField Finset Polynomial
open RealQuadraticModularity (Qb)

def cb (k : ℕ) : ℤ[X] := (Chebyshev.S ℤ k + Chebyshev.S ℤ ((k : ℤ) - 1)).comp (X - 2)

section
variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F}
def pk (k : HilbertQuasimodularForms.T F → ℕ) (ν : F) : ℂ := ∏ τ : HilbertQuasimodularForms.T F, ((τ ν : ℝ) : ℂ) ^ k τ
def ch (k : HilbertQuasimodularForms.T F → ℕ) (γ : IntegralParamQuaternionAlgebra a b) : ℝ := ∏ τ : HilbertQuasimodularForms.T F, aeval (τ (4 * γ.re ^ 2 / nr γ)) (cb (k τ))
def HarmonicPolynomials (a b : 𝓞 F) (k : HilbertQuasimodularForms.T F → ℕ) : Submodule ℂ (IntegralParamQuaternionAlgebra a b → ℂ) := Submodule.span ℂ {P | ∃ ξ : HilbertQuasimodularForms.T F → Fin 4 → ℂ,
  (∀ τ : HilbertQuasimodularForms.T F, ((τ (a : F) * τ (b : F) : ℝ) : ℂ) * ξ τ 0 ^ 2 - ((τ (b : F) : ℝ) : ℂ) * ξ τ 1 ^ 2 - ((τ (a : F) : ℝ) : ℂ) * ξ τ 2 ^ 2 + ξ τ 3 ^ 2 = 0) ∧
    P = fun γ => ∏ τ : HilbertQuasimodularForms.T F, (∑ c, ξ τ c * ((τ (co γ c) : ℝ) : ℂ)) ^ (2 * k τ)}
variable (l : ℕ) (St : Finset (Ideal (𝓞 F))) {h : ℕ} (B : Ideal (𝓞 F) → Fin h → Fin h → Finset (IntegralParamQuaternionAlgebra a b)ˣ)
end

end CompatibleSystemConstruction
end G
end PadicSections
