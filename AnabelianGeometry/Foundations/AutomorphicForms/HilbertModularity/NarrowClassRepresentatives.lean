import Mathlib
import AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.FixedFieldStatements
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.FiniteIndex

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField
open scoped commutatorElement

def IsNarrowClassRepresentatives (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (𝒜 : Finset (Ideal (𝓞 (Fx W)))) : Prop :=
  (∀ 𝔱 ∈ 𝒜, 𝔱 ≠ ⊥) ∧ ∀ 𝔞 : Ideal (𝓞 (Fx W)), 𝔞 ≠ ⊥ → ∃ 𝔱 ∈ 𝒜, ∃ α β : 𝓞 (Fx W),
    HilbertQuasimodularForms.Pos α ∧ HilbertQuasimodularForms.Pos β ∧ Ideal.span {α} * 𝔞 = Ideal.span {β} * 𝔱

end RealQuadraticModularity
end G
end PadicSections
