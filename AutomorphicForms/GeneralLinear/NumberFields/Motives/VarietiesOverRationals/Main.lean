import AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Automorphy
import AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.CohomologyRepresentation
import AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.AbsoluteCover
import GaussianModel.Varieties.Main

namespace GeneralLinearForms.Link

theorem V.holds : V.Core := V.core V.s_ground GaussianVarieties.holds

theorem varietiesComplete : AllVarieties HasCompletion := V.completions V.holds

end GeneralLinearForms.Link
