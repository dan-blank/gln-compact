import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import ZilberPink.ModularCurves.Statement
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.GeneralField.Statements
import ZilberPink.Modular.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusHeights

open ZilberPinkModular

noncomputable section

example : IsAlgClosed ZilberPinkModularCurves.Qb := inferInstance

end

end ZilberPinkModular.MixedModularTorusHeights
