import Mathlib
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace DigitBackgroundSet

open Finset KummerReductionSourceData

variable {K : Type} [Field K]

def arc (n st len : ℕ) : Finset ℕ := (range len).image fun x => (st + x) % n

end DigitBackgroundSet
end G
end PadicSections
