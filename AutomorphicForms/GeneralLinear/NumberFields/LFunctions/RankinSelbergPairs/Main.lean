import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Assembly
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Cells
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.RightInvariance
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.HoweVectors
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.MirabolicSupport
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.IntegralMatrices
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalisedDatum
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Stability
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Monomials
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LaurentSeries
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.WhittakerModels
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.TwistFactors
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.ChevalleyCongruenceTheorem
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.DeepHeckeCharacters
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.Unfolding
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.EulerProduct
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.PoissonSummation
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.PatternMeans
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.ArchimedeanColumnIntegral
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.RootExchange
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.FactorisedWhittakerFunctions
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.GlobalEquation
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalEquation
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.FactorsOfProduct
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.ResidueDegrees
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.InverseRootsUnique
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Locality
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Injectivity

namespace GeneralLinearForms.Pairs
section
variable (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K]
theorem models : St_models K := s_models K (s_howe K) (s_mirabolic K)
theorem monomials : St_monomials K := s_monomials K (s_cells K) (s_invariant K) (s_howe K) (s_mirabolic K)
theorem stable : St_stable K := s_stable K (s_cells K) (s_howe K) (s_localised K (s_mirabolic K) s_matrices)
theorem global : St_global K :=
  s_global K (s_cells K) (models K) (s_unfold K) (s_euler K) (s_poisson K) (s_exchange K (s_series K) (s_patterns K) (s_vector K)) (factorisedWhittakerSpace₂ K)
theorem factors : St_factors K := s_factors K (monomials K) (s_series K) (models K) (s_twists K)
  (s_equation K (stable K) (monomials K) (s_series K) (models K) (s_twists K) (s_characters K (s_chevalley K)) (global K))
end

end GeneralLinearForms.Pairs
