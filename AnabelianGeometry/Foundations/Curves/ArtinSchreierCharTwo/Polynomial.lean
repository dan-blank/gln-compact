import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

def artinSchreierPolyRatFunc (K : Type) [Field K] (p : ℕ) (f : RatFunc K) : (RatFunc K)[X] :=
  X ^ p - X - C f

variable {K : Type} [Field K] {p : ℕ} {f : RatFunc K}

end G
end PadicSections
