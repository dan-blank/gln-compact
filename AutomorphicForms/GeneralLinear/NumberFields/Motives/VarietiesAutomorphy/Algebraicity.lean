import AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.CohomologyParameters
import AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.WeightsCompatibleSystems
import GaussianModel.Cohomology.Weil.Zeta
import GaussianModel.FiniteCovers.Main
import GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Main

namespace GeneralLinearForms.Link

theorem varietiesAreAlgebraic : VarietiesAreAlgebraic := varietiesAreAlgebraic_of varietiesAreParameters GaussianCohomology.Weil.riemannHypothesis FiniteCoverTheory.Main.integral

theorem joinVarietiesPotential : JoinVarietiesPotential :=
  joinVarietiesPotential_of varietiesAreParameters GaussianCohomology.Weil.riemannHypothesis FiniteCoverTheory.Main.integral fun _ _ _ _ _ f h a => by apply FormsAsCovers.Summit.Main.geometry <;> assumption

end GeneralLinearForms.Link
