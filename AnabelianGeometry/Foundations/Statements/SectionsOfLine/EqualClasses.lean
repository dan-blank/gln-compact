import AnabelianGeometry.Foundations.Statements.GraphsOfMaps.Basic
import AnabelianGeometry.Foundations.Statements.SectionsOfLine.AlgebraicOverFunctionField

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

def C0 (l : ℕ) {k : Type} [Field k] (c : k ≃+* k) : Prop := ∀ (e : ℕ) (η : k), η ^ l ^ e = 1 → c η = η
section
variable {K : Type} [Field K] (p l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))
def FiniteMarkedPoints : Set (HE.Cl K) := {x | some x ∈ Set.range a}
def PointsDistinctAtPlace (u : ValuationSubring (HE.Cl K)) : Prop := u ≠ ⊤ ∧ ∀ x ∈ FiniteMarkedPoints a, ∀ y ∈ FiniteMarkedPoints a, x ≠ y → u.valuation (x - y) = 1
end
end PuncturedLineSections
end G
end PadicSections
