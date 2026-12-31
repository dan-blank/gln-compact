import AnabelianGeometry.Foundations.Statements.Places.Basic
import AnabelianGeometry.Foundations.Statements.Tripod.Main
import AnabelianGeometry.Foundations.Statements.KummerTheory.OrderAtPlace
import AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters
import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

namespace PadicSections
namespace G
namespace LineMinusPoints

open AffineCurveCorrespondences

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def Lin (Y : Cv K) (a : ℕ) (y : HE.Cl K) (T : Finset (HE.Cl K)) : Prop := Y.F.toSubfield = SubfieldWithFiniteConstants p {y} a ∧ (∀ t ∈ T, t ^ p ^ a = t) ∧
  ∀ v : ValuationSubring (HE.Cl K), v ≠ ⊤ → (Gd Y.F Y.S v ↔ ∀ t ∈ T, v.valuation (y - t) = 1)
end LineMinusPoints
end G
end PadicSections
