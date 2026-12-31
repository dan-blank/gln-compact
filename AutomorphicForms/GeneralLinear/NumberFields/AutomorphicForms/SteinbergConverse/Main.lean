import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Assembly
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.IwahoriWhittaker
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LocalFactors
import AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.LowerBlockOperators
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Limit
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.PointwiseBound
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.SupremumToNorm
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.FirstSupremumBound
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.SecondSupremumBound
import AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParahoricProjections.AdjointOperator

namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground

theorem converse (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_converse k :=
  converse_of k (s_loc k (s_braid k) (steinbergTwistSinglePlace_holds k) (steinbergKirillov_holds k)) (s_op k (s_braid k) (s_norm k) (first_supremum_bound k) (second_supremum_bound k)) (s_point k) (s_limit k (s_ht k) (s_ready k (s_fac k)))
end GeneralLinearForms.Steinberg
