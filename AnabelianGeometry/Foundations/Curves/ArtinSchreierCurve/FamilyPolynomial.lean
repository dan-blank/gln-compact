import Mathlib
import AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem
import AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Defs

noncomputable section

namespace PadicSections
namespace G
open Polynomial

def binomialFamilyPoly {K : Type} [Field K] (N : ℕ) (t : K) : K[X] := X ^ (2 * N) + C t * X ^ N

end G
end PadicSections
