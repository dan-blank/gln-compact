import Mathlib
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel

noncomputable section

namespace PadicSections
namespace G
namespace ModelConstruction

open KummerReductionSourceData

def xw {I : Type} {q : ℕ} (u : List (I → Fin q)) (i : I) : ℕ :=
  ∑ pos : Fin u.length, ((u.get pos) i).val * q ^ (pos : ℕ)

end ModelConstruction
end G
end PadicSections
