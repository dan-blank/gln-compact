import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Main
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.RankinSelbergFactors
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Theorem

namespace GeneralLinearForms.GodementJacquetLocalFactors
variable (K : Type) [Field K] [NumberField K]
theorem rankin : St_rankin K := s_rankin WeightedShifting.testFunctions_holds WeightedShifting.result K
theorem rankinFactors : RankinFactors K :=
  have := Main.Top.s_Ra_adelesLocallyCompact K
  (rankin K).1
end GeneralLinearForms.GodementJacquetLocalFactors
