import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def InfinitelyManyPlacesOfFunField : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
    Infinite (B.HPlace ka K)

end FunctionFieldLFunctionRoots
end G
end PadicSections
