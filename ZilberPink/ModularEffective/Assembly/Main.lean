import Mathlib
import ZilberPink.ModularEffective.Assembly.Reduction
import ZilberPink.ModularEffective.Geometric.WeakZilberPinkData

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.Final

theorem leaves : Leaves := leaves_of C.weakZilberPink_of_modularLogarithms
end ModularEffective.Final
