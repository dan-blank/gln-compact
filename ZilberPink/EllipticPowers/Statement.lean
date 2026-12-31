import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import ZilberPink.ModularCurves.Statement
import ZilberPink.Modular.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticPowers

open NumberField MvPolynomial

noncomputable section

structure LegendreCurveWithLattice where
  l : ℂ
  L : PeriodPair
  alg : IsAlgebraic ℚ l
  ne0 : l ≠ 0
  ne1 : l ≠ 1
  g2 : L.g₂ = 4 / 3 * (l ^ 2 - l + 1)
  g3 : L.g₃ = 4 / 27 * ((l + 1) * (l - 2) * (2 * l - 1))

variable (E : LegendreCurveWithLattice)

end

end EllipticPowers
