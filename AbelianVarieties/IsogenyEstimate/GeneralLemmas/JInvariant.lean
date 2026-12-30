import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G.JInvariantHeightBound

open Height MvPolynomial AdmissibleAbsValues

noncomputable section

variable {K : Type*} [Field K]

def mon (a b : ℕ) (c : K) : MvPolynomial (Fin 2) K :=
  monomial (Finsupp.single 0 a + Finsupp.single 1 b) c

def P0 : MvPolynomial (Fin 2) K :=
  mon 6 0 (256 : K) + mon 5 1 (-768) + mon 4 2 1536 + mon 3 3 (-1792) + mon 2 4 1536 +
    mon 1 5 (-768) + mon 0 6 256

def P1 : MvPolynomial (Fin 2) K :=
  mon 4 2 (1 : K) + mon 3 3 (-2) + mon 2 4 1

def pp : Fin 2 → MvPolynomial (Fin 2) K := ![P0, P1]

end

end IsogenyEstimate.G.JInvariantHeightBound
