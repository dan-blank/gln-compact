import Mathlib
import AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtensionDefs
import AnabelianGeometry.Foundations.FundamentalGroups.GeometricInertia.Defs

noncomputable section

namespace PadicSections
namespace G

open B

@[reducible] def constantExtensionAlgebra (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] :
    Algebra (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) :=
  (Subfield.inclusion (glCst_le ka K)).toAlgebra

end G
end PadicSections

end
