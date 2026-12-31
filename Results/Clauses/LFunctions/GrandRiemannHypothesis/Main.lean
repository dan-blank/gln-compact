import Results.Clauses.LFunctions.GrandRiemannHypothesis.Assembly
import Results.Clauses.LFunctions.GrandRiemannHypothesis.EulerProductBound
import Results.Clauses.LFunctions.GrandRiemannHypothesis.OrderOfGrowth
import Results.Clauses.LFunctions.Poles.Main
import Results.Clauses.LFunctions.RankinSelberg.Main
import Results.Clauses.LFunctions.LanglandsLifts.Main
import Results.Clauses.LFunctions.SerreFactors.Main
import Functoriality.SmallRank.EllipticCurves.Conductor.LevelEqualsConductor


theorem MainClauses.ArithmeticGeometry.grand_riemann_hypothesis_holds : MainClauses.ArithmeticGeometry.Grand :=
  MainClauses.ArithmeticGeometry.Grand.glue MainClauses.ArithmeticGeometry.Grand.euler MainClauses.ArithmeticGeometry.Grand.order TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds (Collection.Top.langlandsGroup.2.1.imp fun _ h => h.1)
    MainClauses.ArithmeticGeometry.poles_main.2.1 MainClauses.ArithmeticGeometry.pairs MainClauses.ArithmeticGeometry.grand_riemann_langlands_lFunctions_holds MainClauses.ArithmeticGeometry.poles_main.1 MainClauses.ArithmeticGeometry.serreFactors.1
