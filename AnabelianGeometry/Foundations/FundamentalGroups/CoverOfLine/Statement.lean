import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

variable {k : Type} [Field k]

abbrev lineCoverFixingSubgroup (l : ℕ) {n : ℕ} (b : Fin n → Option k) (z : MarkedLineTower l b) : Subgroup (MarkedLineGaloisGroup l b) :=
  (IntermediateField.adjoin (RatFunc k) {z}).fixingSubgroup

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
