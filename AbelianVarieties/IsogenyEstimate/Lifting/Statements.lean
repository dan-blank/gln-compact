import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.L

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Objects

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 y1 : L) (hx : x1 ∈ O) (hy : y1 ∈ O)

def evT : MvPolynomial (Fin 2) O →+* O := MvPolynomial.eval ![⟨x1, hx⟩, ⟨y1, hy⟩]

def pT : Ideal (MvPolynomial (Fin 2) O) :=
  RingHom.ker ((IsLocalRing.residue O).comp (evT O x1 y1 hx hy))

instance pT.isPrime : (pT O x1 y1 hx hy).IsPrime := RingHom.ker_isPrime _

def AA : Type := Localization.AtPrime (pT O x1 y1 hx hy)

instance AA.commRing : CommRing (AA O x1 y1 hx hy) :=
  inferInstanceAs (CommRing (Localization.AtPrime (pT O x1 y1 hx hy)))

instance AA.algebraPoly : Algebra (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin 2) O) (Localization.AtPrime (pT O x1 y1 hx hy)))

instance AA.algebraO : Algebra O (AA O x1 y1 hx hy) :=
  inferInstanceAs (Algebra O (Localization.AtPrime (pT O x1 y1 hx hy)))

instance AA.isLocalization : IsLocalization (pT O x1 y1 hx hy).primeCompl (AA O x1 y1 hx hy) :=
  inferInstanceAs (IsLocalization (pT O x1 y1 hx hy).primeCompl
    (Localization.AtPrime (pT O x1 y1 hx hy)))

end Objects

end

end IsogenyEstimate.L
