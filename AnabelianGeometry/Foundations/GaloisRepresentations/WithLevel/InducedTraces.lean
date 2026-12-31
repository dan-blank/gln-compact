import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

def EtOrd : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ) (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (et : HE.GK K →* (PadicAlgCl l)ˣ), GalOf pi M ch et → ∀ g, et g ^ orderOf ch = 1

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
