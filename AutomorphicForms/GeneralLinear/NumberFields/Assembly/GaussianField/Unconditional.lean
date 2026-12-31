import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Main
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Theorem

namespace GeneralLinearForms.NoTransfers
theorem end_core : Descent.Core := (gauss TwistedTrace.twisted s_growth).2.2
end GeneralLinearForms.NoTransfers
