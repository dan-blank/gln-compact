import AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Main
import AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverNumberFields.RestrictionOfScalars

namespace GeneralLinearForms.Link
variable (K : Type) [Field K] [NumberField K]

theorem varietiesCompleteOver : AllVarietiesOver K HasCompletion := W.all W.s_res varietiesComplete K

end GeneralLinearForms.Link
