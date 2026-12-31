import Functoriality.SmallRank.TraceFormula.CMBaseChange.PlaceCorrespondence
import Functoriality.SmallRank.TraceFormula.CMBaseChange.GeometricComparison
import Functoriality.SmallRank.TraceFormula.CMBaseChange.ArchimedeanDescent
import Functoriality.SmallRank.HarmonicAnalysis.FiniteOrderFactorisation.ArchimedeanGroup
import Functoriality.SmallRank.TraceFormula.CMBaseChange.SmoothTraceIdentity
import Functoriality.SmallRank.TraceFormula.CMBaseChange.CuspidalExpansion
import Functoriality.SmallRank.TraceFormula.CMBaseChange.Positivity
import Functoriality.SmallRank.TraceFormula.CMBaseChange.Separation
import Functoriality.SmallRank.TraceFormula.CMBaseChange.InductionStep
import Functoriality.SmallRank.TraceFormula.CMBaseChange.TanneryLimit
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.PeakElements
import Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
namespace UnitaryWhittaker.R
theorem cm_baseChangeStep_holds : BaseChangeStep := CMInductionStep.step TotallyRealFunctoriality.atom lf desc adms side (pos adms) trace_cuspidal_expansion dict (tri (gc lf unit desc) dict adms) (cmSeparationExpansion_of_cmPlaceDictionary dict trace_cuspidal_expansion)
theorem cm_baseChange_totallyReal (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) : TotallyRealFunctoriality.UPr :=
  cmBaseChangeOfStep_holds smo gl ex existsInfinitePlaceMatching_holds lf (SimpleTraceFormula.fib px smo gl) eta (CMInductionStep.gx gl ex) cm_baseChangeStep_holds
end UnitaryWhittaker.R
