import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

noncomputable section

namespace PadicSections
namespace G

variable {ka K : Type} [Finite ka] [Field K] {l : ℕ}

noncomputable abbrev Fix (H : Subgroup (Gal ka K l)) : IntermediateField K (M ka K l) :=
  IntermediateField.fixedField H

end G
end PadicSections

end
