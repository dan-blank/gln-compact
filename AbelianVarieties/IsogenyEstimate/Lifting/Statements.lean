import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.L

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

def fR (l : R) : R[X] := X * (X - 1) * (X - Polynomial.C l)

end Ring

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

def xA : AA O x1 y1 hx hy := algebraMap (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy) (MvPolynomial.X 0)

def yA : AA O x1 y1 hx hy := algebraMap (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy) (MvPolynomial.X 1)

def lA : AA O x1 y1 hx hy :=
  xA O x1 y1 hx hy - yA O x1 y1 hx hy ^ 2 * Ring.inverse (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1))

def legendreDerivEval (u : AA O x1 y1 hx hy) : AA O x1 y1 hx hy := (derivative (fR (lA O x1 y1 hx hy))).eval u

end Objects

def VanishesOnValuationSubring {L : Type} [Field L] {O : ValuationSubring L} {B : Type} [CommRing B] [Algebra O B]
    (d : Derivation ℤ B B) : Prop :=
  ∀ c : O, d (algebraMap O B c) = 0

end

end IsogenyEstimate.L
