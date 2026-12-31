import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.Part01

noncomputable section

namespace PadicSections
namespace G
namespace DigitBoxFinalEstimate

open Finset Filter KummerReductionSourceData PadicSections.G.DigitBackgroundSet PadicSections.G.DigitBoxMembership PadicSections.G.OverwriteAveraging PadicSections.G.PrescribedArcLengths PadicSections.G.WordCopyCriterion PadicSections.G.ProportionAveraging

variable {K : Type} [Field K]

def P2 (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (i ta : ℕ)
    (R : Finset (Fin i.factorial)) : Finset ℕ :=
  PrescribedPlaces i.factorial (arcsOf X wep blk i.factorial ta) ∪ R.image Fin.val

def g2 (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (i ta : ℕ)
    (R : Finset (Fin i.factorial)) (σ : {a // a ∈ R} → ↥(backgroundLetters (qq X))) : ℕ → Fin 3 → ℕ :=
  gS i.factorial R σ (fun y => (pv i.factorial (arcsOf X wep blk i.factorial ta) y).getD 0)

end DigitBoxFinalEstimate
end G
end PadicSections
