import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteFrobenius

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace ProfiniteFrobeniusExtension

open ProfiniteFrobeniusOnConstants

variable (p : ℕ) [Fact p.Prime]

abbrev PrimeRatFuncField : Type := RatFunc (ZMod p)

abbrev LL : Type := AlgebraicClosure (PrimeRatFuncField p)

def FunctionFieldClosureCopy : Type := LL p

instance : Field (FunctionFieldClosureCopy p) := inferInstanceAs (Field (LL p))

instance : IsAlgClosed (FunctionFieldClosureCopy p) := inferInstanceAs (IsAlgClosed (LL p))

end ProfiniteFrobeniusExtension
end G
end PadicSections
