import Mathlib
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.SeparablePolynomial

noncomputable section

namespace PadicSections
namespace G
namespace SeparableRootExtension

open Polynomial HE ConstantResidueUnique SeparableGeneratorBezout

variable (p : ℕ) [Fact p.Prime]

local notation "E" => separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p)

end SeparableRootExtension
end G
end PadicSections
