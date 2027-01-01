import Mathlib
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

noncomputable section

namespace PadicSections
namespace G
namespace FrobSigA

open Polynomial

variable (p : ℕ) [Fact p.Prime]

abbrev fsK : Type := RatFunc (ZMod p)
abbrev fsC : Type := AlgebraicClosure (fsK p)
instance fsC_charP : CharP (fsC p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (fsC p)).injective p

end FrobSigA
end G
end PadicSections

end
