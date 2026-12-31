import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.TraceIntegrality
import AnabelianGeometry.Foundations.Statements.HeckeCongruence.Part02

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleSystemConstruction

open Classical NumberField Finset MeasureTheory
open RealQuadraticModularity (Fx Qb sr)

section
variable {F : Type} [Field F] [NumberField F]
def Bd (V : HilbertQuasimodularForms.T F → ℤ) (f : (HilbertQuasimodularForms.T F → ℂ) → ℂ) : Prop := (∃ Δ, HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ ∧ HilbertQuasimodularForms.IsHilbertModular Δ V f) ∧ ∃ B : ℝ, ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, HilbertQuasimodularForms.ph V f z ≤ B
end
end CompatibleSystemConstruction
end G
end PadicSections
