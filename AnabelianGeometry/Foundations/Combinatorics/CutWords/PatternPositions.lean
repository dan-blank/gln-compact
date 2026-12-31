import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Defs

noncomputable section

namespace PadicSections
namespace G
namespace BlockPositionFacts

open DigitBackgroundSet KummerReductionSourceData

variable {K : Type} [Field K]

def laN (X : Src K) (nn : ℕ) (j : Fin X.J) : ℕ := (X.la j nn).val

def aN (X : Src K) (nn : ℕ) (j : Fin X.J) : ℕ := nn - laN X nn j

def rN (X : Src K) (nn : ℕ) (j j'' : Fin X.J) : ℕ := (nn - laN X nn j'' + nn - aN X nn j % nn) % nn

end BlockPositionFacts
end G
end PadicSections
