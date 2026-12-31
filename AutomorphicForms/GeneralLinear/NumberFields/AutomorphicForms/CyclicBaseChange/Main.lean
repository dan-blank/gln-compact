import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.CriticalLineQuotient
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.CriticalStrip
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.LocalPolynomials
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.StandardFunctions
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.SupercuspidalCriterion
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.ArtinHeckeCharacter
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.SplitPlacesDetermine
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.TestFormLifts
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.MackeyFormula
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Main

namespace GeneralLinearForms.Cyclic

theorem main : St_cyclic := cyclic_of TwistedTrace.all s_std (first_of s_line s_strip s_poly) s_crit s_stages fun k K _ _ _ _ _ _ p =>
  ⟨s_eta k K p, s_force k K p, s_lift k K p, s_down k K, s_mackey k K p, s_up k K⟩
end GeneralLinearForms.Cyclic
