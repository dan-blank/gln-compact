import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Defs

noncomputable section

namespace PadicSections
namespace G
namespace DigitBackgroundSet

open Finset KummerReductionSourceData

variable {K : Type} [Field K]

def backgroundLetters (q : ℕ) : Finset (Fin 3 → ℕ) :=
  (range q).biUnion fun d => {![d, 0, q - 1], ![d, q - 1, 0], ![d, q - 1, q - 1]}

abbrev FreeDigitWord (q i : ℕ) : Type := Fin i.factorial → ↥(backgroundLetters q)

end DigitBackgroundSet
end G
end PadicSections
