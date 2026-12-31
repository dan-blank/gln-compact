import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.RelationStatements

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_eq_of_isUnif₁₅ {V : B.HPlace ka K} {t s : K} (ht : B.IsUnif V t) (hs : B.IsUnif V s) :
    V.1.valuation t = V.1.valuation s :=
  le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)

end FunctionFieldLFunctionRoots
end G
end PadicSections
