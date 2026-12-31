import Results.Clauses.LFunctions.LanglandsLifts.FromLanglandsGroup
import Results.Clauses.LFunctions.Poles.EulerProduct
import GaussianModel.RankTwo.CombinedTheorems


theorem MainClauses.ArithmeticGeometry.grand_riemann_langlands_lFunctions_holds : MainClauses.ArithmeticGeometry.Lift.GrandRiemann :=
  MainClauses.ArithmeticGeometry.Lift.grandRiemann_of (Collection.Top.langlandsGroup.2.1.imp fun _ h => h.1)
    (MainClauses.ArithmeticGeometry.LFunctionPoles.withPoles LocalLanglandsTheory.compatibilityPrerequisites_holds Collection.Top.langlandsGroup.2.2.grandRiemann)
