import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.DigitExtraction

noncomputable section

namespace PadicSections
namespace G
namespace PrescribedArcLengths

open Finset KummerReductionSourceData PadicSections.G.DigitBackgroundSet

variable {K : Type} [Field K]

def PrescribedPlaces (n : ℕ) (arcs : List (ℕ × List (Fin 3 → ℕ))) : Finset ℕ :=
  (range n).filter (fun y => (pv n arcs y).isSome)

end PrescribedArcLengths
end G
end PadicSections
