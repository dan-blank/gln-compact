import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.TransfersStatement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.InfinitePlaces.FromEveryForm
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.CriticalLineZeros
import AutomorphicForms.GeneralLinear.BridgeTransfers.WeakTransfers

namespace GeneralLinearForms.Link

theorem seamedBare : ConsequencesOfTransfers := fun t =>
  have ⟨p, w⟩ := AdelicTransferComparison.toBoth t
  have h := GeneralLinearForms.main.2.2.2.1 p w
  ⟨h.1, fun K _ _ => ⟨(h.2 K).1, (h.2 K).2.1, (lineTransfers p w K).1, (lineTransfers p w K).2, (h.2 K).2.2.2⟩⟩

end GeneralLinearForms.Link
