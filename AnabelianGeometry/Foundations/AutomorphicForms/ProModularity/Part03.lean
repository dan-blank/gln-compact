import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.LinearForm
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.QuasimodularAlgebraicity

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PadicProModularity

open Classical Finset NumberField
open HilbertQuasimodularForms (T UpperHalfPlaneProduct Γ IsFiniteIndexInModularGroup IntegerNormOfAlgebraicInteger Pos IsTotallyPositiveElement ev HasPolynomialTraceGrowth IsQuasimodular₂ BoundedQuasimodularSeries IsHilbertModular emb cv FourierExpansionInjectiveAt QuasimodularDimensionBoundAt MaximalCoeffSmallTraceAt)

section
variable (l : ℕ) [Fact l.Prime]

def N1 {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (μ : 𝓞 F) : Prop :=
  ∀ τ : T F, abv (emb Ω hΩ τ μ - 1) ≤ abv ((4 * l : ℕ) : Ω)

end

end PadicProModularity
end G
end PadicSections
