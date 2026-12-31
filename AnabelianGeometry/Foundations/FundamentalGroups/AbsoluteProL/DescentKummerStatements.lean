import Mathlib
import AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtensionDefs

noncomputable section

namespace PadicSections
namespace G

def FrobeniusLiftExists : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    l.Prime → (l : ka) ≠ 0 → B.IsFunField ka K → ∃ ph : Gal ka K l, ActsAs ka K l ph 1

end G
end PadicSections

end
