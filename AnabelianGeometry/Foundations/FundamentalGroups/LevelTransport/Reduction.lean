import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs
import AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity
import AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.DegreeHomomorphism
import AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main

noncomputable section

namespace PadicSections
namespace G

def FiniteExtensionIsFunctionField₂ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K → ∀ M : IntermediateField K (HE.Cl K),
    FiniteDimensional K M →
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p) (_ : Algebra F M), B.IsFunField F M

end G
end PadicSections
