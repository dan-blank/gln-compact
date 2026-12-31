import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.FractionalPartDigits
import AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.BoxCoordinates
import AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.DigitCount
import AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.PrescribedPlaces

noncomputable section

namespace PadicSections
namespace G
namespace WordCopyCriterion

open Finset KummerReductionSourceData PadicSections.G.DigitBackgroundSet PadicSections.G.DigitBoxMembership PadicSections.G.OverwriteAveraging PadicSections.G.PrescribedArcLengths

variable {K : Type} [Field K]

abbrev ReadPlaceIndex (X : Src K) (l : ℕ) (j : Fin X.J) : Type := Fin l × {j' : Fin X.J // j' ≠ j}

def rho (X : Src K) (n ta o l N : ℕ) (hn : 0 < n) (j : Fin X.J) (k : Fin N × ReadPlaceIndex X l j) : Fin n :=
  ⟨(ta + (X.la j n).val + o + (k.1 : ℕ) * l + (k.2.1 : ℕ) + n - (X.la k.2.2.1 n).val) % n, Nat.mod_lt _ hn⟩

def gS (n : ℕ) (R : Finset (Fin n)) {q : ℕ} (σ : {a // a ∈ R} → ↥(backgroundLetters q)) (g0 : ℕ → Fin 3 → ℕ) :
    ℕ → Fin 3 → ℕ := fun y =>
  if hh : ∃ hy : y < n, (⟨y, hy⟩ : Fin n) ∈ R then (σ ⟨⟨y, hh.1⟩, hh.2⟩).1 else g0 y

end WordCopyCriterion
end G
end PadicSections
