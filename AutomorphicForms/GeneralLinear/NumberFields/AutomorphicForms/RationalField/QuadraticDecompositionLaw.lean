import AutomorphicForms.GeneralLinear.NumberFields.Assembly.GaussianField.UnconditionalSteps
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.Steps

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Descent
namespace Decomp
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem pos (w : Pl K) : 0 < w.asIdeal.ramificationIdx (𝓞 k) ∧ 0 < w.asIdeal.inertiaDeg (𝓞 k) := by
  obtain ⟨T, hT, -, e, -⟩ := s_GodementJacquet_St_fib k K (w.under (𝓞 k))
  exact ⟨e w ((hT w).2 rfl), ((numberFieldPlaces_aux_holds k K).2.2 w).1⟩

end Decomp
open Decomp

end GeneralLinearForms.NoTransfers
