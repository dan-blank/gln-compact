import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
set_option autoImplicit false

open MvPolynomial

namespace SiegelZilberPink.F

local notation "Kb" b => IntermediateField.adjoin ℚ (Set.range b)

end SiegelZilberPink.F

open SiegelZilberPink.F
