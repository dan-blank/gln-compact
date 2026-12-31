import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Composition
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.LocalFactorsAgree
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.FunctionalEquationUniqueness
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.SwanIntegrand
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.WeilMeasureMass
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.MeasureAndSpectrum
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.AtomAtZero
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.DedekindZeta
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.ZerosGiveConductor
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.RationalField
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.HerbrandFunction
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.NumberField

namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

theorem eqnApi : FunctionalEquationRules := s_eqn s_cancel

theorem one : One := one_of s_cross (rationalConductorFormulaStep_holds eqnApi s_codim (s_mass s_codim) s_atom s_zeta s_xi)

theorem conductor (t : AllWeakTransfers) (h : Match) : ∀ R : Family, IsRec R → ∀ (K : Type) [Field K] [NumberField K], Conductor K R :=
  conductor_of one (numberFieldConductorFormulaStep_holds eqnApi s_codim (s_mass s_codim) s_zeta herbrandIntegralFormula_holds) t h

end GeneralLinearForms.EpsilonFactors₂
