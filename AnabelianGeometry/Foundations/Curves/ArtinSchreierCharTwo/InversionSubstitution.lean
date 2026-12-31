import Mathlib
import AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Defs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K]

def kloostermanRatFunc (a : K) : RatFunc K := RatFunc.X ^ 21 + (algebraMap K (RatFunc K) a / RatFunc.X) ^ 21

end G
end PadicSections
