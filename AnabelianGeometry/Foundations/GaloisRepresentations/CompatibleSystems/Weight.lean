import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.TraceIntegrality
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleSystemConstruction

open Classical NumberField Finset
open RealQuadraticModularity (Fx Qb sr)

section
variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F}
def th (s : F) (φ P : IntegralParamQuaternionAlgebra a b → ℂ) (z : HilbertQuasimodularForms.T F → ℂ) : ℂ := ∑' γ : IntegralParamQuaternionAlgebra a b, φ γ * P γ * HilbertQuasimodularForms.eF (s * nr γ) z
def ea (x : F) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Algebra.trace ℚ F x : ℚ) : ℂ))
def pr (s : F) (γ η : IntegralParamQuaternionAlgebra a b) : F := 2 * s * (γ * star η).re
end
def ForAllThetaData (X : ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), F → (IntegralParamQuaternionAlgebra a b → ℂ) → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (s : F) (φ : IntegralParamQuaternionAlgebra a b → ℂ), IsTotallyDefinite a b →
  2 ≤ Module.finrank ℚ F → HilbertQuasimodularForms.IsTotallyPositiveElement s → IsFiniteSchwartzFunction φ → X F a b s φ
def T0 : Prop := ForAllThetaData fun F _ _ a b s φ => (∀ ν : F, {γ | φ γ ≠ 0 ∧ s * nr γ = ν}.Finite) ∧ ∀ k, ∀ P ∈ HarmonicPolynomials a b k,
  DifferentiableOn ℂ (th s φ P) (HilbertQuasimodularForms.UpperHalfPlaneProduct F) ∧ ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, Summable fun γ => φ γ * P γ * HilbertQuasimodularForms.eF (s * nr γ) z
end CompatibleSystemConstruction
end G
end PadicSections
