import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B UltralimitFunctionField

variable (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l m : ℕ) (S : Set (HPlace k L))

def frattiniLayer : Type := FrattiniLayerField k L A l m S

instance : Field (frattiniLayer k L A l m S) := inferInstanceAs (Field (FrattiniLayerField k L A l m S))

instance : Algebra L (frattiniLayer k L A l m S) := inferInstanceAs (Algebra L (FrattiniLayerField k L A l m S))

instance : Algebra k (frattiniLayer k L A l m S) :=
  ((algebraMap L (frattiniLayer k L A l m S)).comp (algebraMap k L)).toAlgebra

variable {k L A l m S}

variable (k L A l m S)

variable {k L A l m S}

end MarkedCurveModel
end G
end PadicSections
