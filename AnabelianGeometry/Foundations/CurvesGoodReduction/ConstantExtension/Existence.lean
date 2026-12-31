import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.Defs

noncomputable section

namespace PadicSections
namespace V

open B
open scoped TensorProduct

variable (K F : Type) [Field K] [Field F] [Algebra K F]

abbrev FunFieldAlgClosure : Type := AlgebraicClosure F

abbrev ConstantsAlgClosure₂ : Type := ↥(algebraicClosure K (FunFieldAlgClosure F))

instance isAlgClosed_constantsAlgClosure₂ : IsAlgClosed (ConstantsAlgClosure₂ K F) :=
  IsAlgClosure.isAlgClosed K

end V
end PadicSections
