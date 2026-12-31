import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.InertiaCorrespondence
import AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Conclusions
import AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity
import AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants
import AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Statement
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
