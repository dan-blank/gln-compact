import ForMathlib.Derivation.Unramified
import ForMathlib.CommutativeAlgebra.Localization.Specialization
import ForMathlib.Field.Transcendence.Dimension
import ForMathlib.Field.Embedding
import ForMathlib.LinearAlgebra.BaseChange.Basic

open Module IntermediateField

namespace Derivation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

section Extends

variable {R F L : Type*} [CommRing R] [Field F] [Field L] [Algebra R F] [Algebra R L] [Algebra F L]

def Extends (D' : Derivation R L L) (D : Derivation R F F) : Prop :=
  ∀ a, D' (algebraMap F L a) = algebraMap F L (D a)

variable [CharZero F] [IsScalarTower R F L] (D : Derivation R F F)

end Extends

end Derivation
