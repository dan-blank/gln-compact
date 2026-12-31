import Mathlib
import AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Conclusions

noncomputable section

namespace PadicSections
namespace G
namespace PrimeConstantsFixed

open HE

variable {p : ℕ} [hp : Fact p.Prime]

instance charA1 : CharP (RatFuncZModClosure p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFuncZModClosure p)).injective p

end PrimeConstantsFixed
end G
end PadicSections

end
