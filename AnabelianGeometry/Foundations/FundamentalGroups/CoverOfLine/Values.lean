import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.AlgebraicClosures
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableFunctions
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

variable {k k1 : Type} [Field k] [Field k1] [IsAlgClosed k]

def ratFuncToTower (l : ℕ) {n : ℕ} (b : Fin n → Option k) (th : k1 ≃+* k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z})) : RatFunc k1 →+* MarkedLineTower l b :=
  (IntermediateField.fixedField (lineCoverFixingSubgroup l b z)).val.toRingHom.comp
    (ratFuncEquivFixedField l b th z ht).toRingHom

variable (l : ℕ) {n : ℕ} (b : Fin n → Option k) (th : k1 ≃+* k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z}))

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
