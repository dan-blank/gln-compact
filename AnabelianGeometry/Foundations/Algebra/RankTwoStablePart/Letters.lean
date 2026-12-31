import AnabelianGeometry.Foundations.Algebra.PolynomialModel.Defs
import AnabelianGeometry.Foundations.Algebra.PolynomialContraction.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def LetterOfDigits (X : Src K) (h : 3 ≤ qq X) (a b e : ℕ) (ha : a < qq X) (hb : b < qq X) (he : e < qq X) :
    SiV X := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨e, he⟩]

def LetterBeta (X : Src K) (h : 3 ≤ qq X) : SiV X :=
  LetterOfDigits X h 1 (qq X - 1) (qq X - 1) (by omega) (by omega) (by omega)
end Hzk
end G
end PadicSections
