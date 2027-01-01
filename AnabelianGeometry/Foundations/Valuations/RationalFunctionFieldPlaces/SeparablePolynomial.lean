import Mathlib
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootResidue
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

noncomputable section

namespace PadicSections
namespace G
namespace SeparableGeneratorBezout

open Polynomial HE ConstantResidueUnique

variable (p : ℕ) [Fact p.Prime]

instance instCharPRatFuncZMod : CharP (RatFunc (ZMod p)) p := inferInstance

end SeparableGeneratorBezout
end G
end PadicSections
