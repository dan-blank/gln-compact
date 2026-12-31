import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.GaloisActionOnAdeles
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.InfinitePlace
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.FinitePlace
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.BumpFunction
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.SplitPlaceTypes
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.CentralCharacter
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.FactorisationAtInfinity
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Eigenform
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.EisensteinPolynomials
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.EllipticPointsFinite
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.FinitePlacesData
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.GeometricSide
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.AdelicMatching
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.FundamentalLemma
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.HilbertNinetyAdeles
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.HasseNormCompanion
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.OrbitUnfolding
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.ScalarAction
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.SpectralSide
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.TestFunctions
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.GeometricSideComplex
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.CommonScalar
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.CompanionMatrices

namespace GeneralLinearForms.TwistedTrace

theorem all : St_all := s_all fun k K _ _ _ _ _ _ _ => ⟨s_ad k K, fun X => ⟨s_core X s_spec (twistedTestFunctionProperties_holds k) (twistedTestFunctionProperties_holds K) (s_side k) (s_side K) (s_bump k) (dixmierMalliavinFactorisation_holds K) (s_arch X)
  (s_trace X (s_geo X s_orb s_comp (adelicHilbertNinety_holds X) (s_hasse X)) (s_finite k)) (s_fin X (s_good X) (s_bad X) (s_glue X) (s_eis k)) (s_carry X), s_carry X⟩,
  s_eig K, s_sign k, s_twist k K, twistedCentralCharacter_holds k K⟩
end GeneralLinearForms.TwistedTrace
