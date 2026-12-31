import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.Algebra.Group.Basic
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs
import Mathlib.NumberTheory.Padics.PadicIntegers
import AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

section
variable {K : Type} [Field K] (p l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))
def FiniteMarkedPoints : Set (HE.Cl K) := {x | some x ∈ Set.range a}
end
end PuncturedLineSections
end G
end PadicSections
