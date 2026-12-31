import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

namespace PadicSections
namespace G

noncomputable def hcDegS {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (S : Finset (B.HPlace ka K)) : ℤ :=
  ∑ V ∈ S, (V.deg : ℤ)

end G

end PadicSections
