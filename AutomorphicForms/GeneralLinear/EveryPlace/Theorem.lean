import AutomorphicForms.GeneralLinear.EveryPlace.UnramifiedToEveryPlaceProof
import GaussianModel.Ramanujan.Main
import GaussianModel.Ramanujan.FormalSchemes.Completion.Main

namespace GeneralLinearForms

theorem main :
    GeneralLinearForms.Main.NoPremise ∧
    GeneralLinearForms.Main.OnProducts ∧
    GeneralLinearForms.Main.OnSoluble ∧
    GeneralLinearForms.Main.OnTransfers ∧
    GeneralLinearForms.Main.EveryPlaceTotallyRealConditional :=
  GeneralLinearForms.Main.bridge RamanujanBound.Main.ramanujan

end GeneralLinearForms
