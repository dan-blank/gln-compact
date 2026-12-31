import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Analysis.Equidistribution.WeylCriterion
import AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.FractionalPartDigits

noncomputable section

namespace PadicSections
namespace G
namespace DigitBoxMembership

open Finset Filter Topology KummerReductionSourceData PadicSections.G.DigitBackgroundSet

variable {K : Type} [Field K]

def Y (X : Src K) (i : ℕ) (P : Finset ℕ) (g : ℕ → Fin 3 → ℕ) (ta : ℕ) (h : FreeDigitWord (qq X) i) (r : Fin X.t) : ℝ :=
  (qq X : ℝ) ^ ta * ((xa X i.factorial (aOf X i.factorial (dP P g h)) (Sum.inr r)).val : ℝ) /
    ((qq X : ℝ) ^ i.factorial - 1)

end DigitBoxMembership
end G
end PadicSections
