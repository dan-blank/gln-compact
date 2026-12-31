import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.BoxCoordinates
import AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.DigitCount
import AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.PrescribedPlaces
import AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.ReadingIndices

noncomputable section

namespace PadicSections
namespace G
namespace ProportionAveraging

open Finset KummerReductionSourceData PadicSections.G.DigitBackgroundSet PadicSections.G.OverwriteAveraging PadicSections.G.PrescribedArcLengths PadicSections.G.WordCopyCriterion

variable {K : Type} [Field K]

def Phi (Q N t : ℕ) (W : Fin t → ℕ) (S : Finset (Fin N)) : Finset (Fin t → ℕ) :=
  (Fintype.piFinset fun _ : Fin t => range (Q ^ N)).filter
    (fun e => ∀ c : Fin N, c ∈ S → ¬ ∀ r, e r / Q ^ (c : ℕ) % Q = W r)

end ProportionAveraging
end G
end PadicSections
