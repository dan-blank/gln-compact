import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

def InfinitelyManyPlaces₂ : Prop :=
  ∀ (ka Dd : Type) [Field ka] [Finite ka] [Field Dd] [Algebra ka Dd], B.IsFunField ka Dd →
    {s : ValuationSubring Dd | s ≠ ⊤}.Infinite

end G
end PadicSections
