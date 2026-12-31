import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.Algebra.Group.Basic
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs
import Mathlib.NumberTheory.Padics.PadicIntegers
import AnabelianGeometry.Foundations.Statements.Tripod.SmallImage
import AnabelianGeometry.Foundations.LFunctions.CharacterSums.RootsModuloLevel
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02
import AnabelianGeometry.Foundations.Statements.SectionsOfLine.AlgebraicOverFunctionField

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

section
variable {K : Type} [Field K] (p l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))
def FiniteMarkedPoints : Set (HE.Cl K) := {x | some x ∈ Set.range a}
def PointsDistinctAtPlace (u : ValuationSubring (HE.Cl K)) : Prop := u ≠ ⊤ ∧ ∀ x ∈ FiniteMarkedPoints a, ∀ y ∈ FiniteMarkedPoints a, x ≠ y → u.valuation (x - y) = 1
end
end PuncturedLineSections
end G
end PadicSections
