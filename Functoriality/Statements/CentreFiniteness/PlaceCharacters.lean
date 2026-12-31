import Functoriality.Statements.CentreFiniteness.PlaceLocalGroups
open NumberField Matrix MvPolynomial
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped ContDiff Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.Z.P
open AutomorphicRepresentation
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
abbrev TT (F : Type) [Field F] := RealPlace₂ F ⊕ ComplexPlace₄ F ⊕ ComplexPlace₄ F
variable (L : InfiniteAdeleMatrix F n →ₗ[ℝ] SmoothFunctionEnd₂ F n)
end AutomorphicRepComparison.Z.P
