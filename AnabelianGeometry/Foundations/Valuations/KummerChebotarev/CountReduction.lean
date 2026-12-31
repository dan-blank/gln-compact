import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs
import AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup

noncomputable section

namespace PadicSections
namespace G

def ValuationRingExtendsAlgebraic : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L], Algebra.IsAlgebraic K L →
    ∀ v : ValuationSubring K, ∃ V : ValuationSubring L, V.comap (algebraMap K L) = v

end G
end PadicSections
