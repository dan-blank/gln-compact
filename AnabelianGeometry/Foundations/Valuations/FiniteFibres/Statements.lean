import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs
import AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup
import AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.MobiusCoordinateStatement

noncomputable section

namespace PadicSections
namespace G

theorem below_top_eq_top {K : Type} [Field K] : HE.below (⊤ : ValuationSubring (HE.Cl K)) = ⊤ := by
  ext x; simp [HE.below, ValuationSubring.mem_comap]

end G
end PadicSections
