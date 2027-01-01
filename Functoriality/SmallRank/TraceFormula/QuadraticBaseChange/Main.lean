import Functoriality.SmallRank.TraceFormula.CMBaseChange.SpectralStatements
import Functoriality.SmallRank.TraceFormula.CMBaseChange.InfinitePlaces
import Functoriality.SmallRank.TraceFormula.SpectralComparison.Places
import Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Functoriality.SmallRank.TraceFormula.CMBaseChange.FundamentalLemmaUnits
import Functoriality.SmallRank.TraceFormula.CMBaseChange.TotallyRealCorrespondence
import Functoriality.SmallRank.TraceFormula.CMBaseChange.AdelicEmbedding
import Functoriality.SmallRank.TraceFormula.CMBaseChange.BanachComplexification
import Functoriality.SmallRank.HarmonicAnalysis.FiniteOrderFactorisation.ArchimedeanGroup
import Functoriality.SmallRank.TraceFormula.CMBaseChange.SmoothTraceIdentity
import Functoriality.SmallRank.TraceFormula.CMBaseChange.CuspidalExpansion
import Functoriality.SmallRank.TraceFormula.CMBaseChange.Positivity
import Functoriality.SmallRank.TraceFormula.CMBaseChange.InductionStep
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.PeakElements
import Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.PlaceCorrespondence
import Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.GeometricComparison
import Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.ArchimedeanDescent
import Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.Separation
namespace UnitaryWhittaker.M
theorem quadratic_baseChangeStep_holds : BaseChangeStep := step TotallyRealFunctoriality.atom lf desc R.adms R.side (R.pos R.adms) R.trace_cuspidal_expansion dict (tri (gc lf unit desc) dict R.adms)
  (quadraticSeparationExpansion_of_traceCuspidalExpansion dict R.trace_cuspidal_expansion)
theorem quadratic_baseChange_totallyComplex (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) : UPm :=
  quadraticBaseChangeOfStep_holds smo gl ex existsArchimedeanInclusion_holds lf (SimpleTraceFormula.fib px smo gl) R.eta (R.CMInductionStep.gx gl ex) quadratic_baseChangeStep_holds
end UnitaryWhittaker.M
