import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Composition
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.PrimeSums
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.PartialOrders
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.OrdersOnLine
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.CompleteLFunction
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Lifts
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.PairsSquaresAdjoint
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.GaloisForm

namespace GeneralLinearForms.Link.LFunctionPoles₂

theorem poleHypothesesForAll : PoleHypothesesForAll₂ := fun K _ _ _ _ _ _ _ _ Λ a => ⟨s_sums K, oneParameterFrequencies_holds, s_main K (s_sums K), s_flow Λ, s_part s_order (s_sums K) Λ, s_rep a⟩

theorem final : End := end_of poleHypothesesForAll (fun _ _ _ _ _ _ _ _ _ _ k _ _ => ⟨s_lifts k, s_pairs k, s_squares k, s_adjoint k⟩) (fun K _ _ => s_whole K) s_gal

end GeneralLinearForms.Link.LFunctionPoles₂
