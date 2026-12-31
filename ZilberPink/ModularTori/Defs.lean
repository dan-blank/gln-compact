import Mathlib
import ZilberPink.Tori.Defs
import ZilberPink.Modular.AxSchanuel.Statement
import ZilberPink.Modular.Reduction.Ultrapower

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularTori

open Filter NumberField IsDedekindDomain ZilberPinkModularCurves IsogenyEstimate ZilberPinkTori
open ZilberPinkModular.Z (hyp AnalyticOnUnitIntervalAlgebra OpenUnitInterval LargeOrbitBoundWith)

noncomputable section

instance isDomain_analytic : IsDomain AnalyticOnUnitIntervalAlgebra := ZilberPinkModular.Z.UltrafilterGermLemmas.R3a_holds

end

end ModularTori
