import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G

namespace IteratedDerivationBound

open MvPolynomial

abbrev P5 : Type := MvPolynomial (Fin 5) ℤ

end IteratedDerivationBound

open MvPolynomial IteratedDerivationBound

end IsogenyEstimate.G
