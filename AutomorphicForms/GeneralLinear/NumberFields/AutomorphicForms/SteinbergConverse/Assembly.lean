import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.UnconditionalLemmas
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldBound
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.TrivialCentralCharacter
import AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParahoricProjections.BraidRelations
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.KirillovLemma
import AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.HeckeEigenfunction
import AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.AndrianovFactorisation
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.HeightsFirstSuccessiveMinimum
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.RightConvolution
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.FourierCoefficients
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.CoefficientOffShortLatticeVectors
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Cusps
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.Kernel
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LevelOneWhittaker
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.CentralWeight
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.BumpFunction
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.BaseFunction
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Support
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.WhittakerIntegrand
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.TruncatedWhittakerProperties
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.KeyLemma
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.ChoiceOfParameters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.ConverseTheorem
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.DeterminantTwist
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.BiquadraticField
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.ChoiceOfPlaces
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Preliminaries

namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground

theorem converse_of (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (loc : St_loc k) (op : St_op k) (point : St_point k) (limit : St_limit k) : St_converse k :=
  s_converse k (s_thick k (s_ht k) (s_kern k (steinbergHeckeEigenfunction_holds k)) loc (s_seed k) (s_zeta k) (steinbergWhittaker_of_cv_ser k (convolutionProperties_holds k) (s_ser k)) (s_V k (s_ser k) (convolutionProperties_holds k))
    (s_key k (s_base k) (s_same k (s_ht k)) op (s_bump k) point (s_line k (s_ht k)) (s_ser k) (convolutionProperties_holds k) (s_ht k) (s_braid k))) limit
end GeneralLinearForms.Steinberg
