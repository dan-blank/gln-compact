import AbelianVarieties.IsogenyEstimate.Velu.Part01
import AbelianVarieties.IsogenyEstimate.Velu.QuotientRule
import AbelianVarieties.IsogenyEstimate.Velu.DifferentialEquation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.V

theorem V5_holds : IsogenyEstimate.V.V5 := IsogenyEstimate.V.RatFuncLeadingTerm.v5_of IsogenyEstimate.V.velu_equation₂

theorem velu_differential_equation : IsogenyEstimate.V.V3b := IsogenyEstimate.V.VeluCommutingDerivations.velu_differential_equation_of IsogenyEstimate.V.normalized_velu_equation V5_holds

end IsogenyEstimate.V
