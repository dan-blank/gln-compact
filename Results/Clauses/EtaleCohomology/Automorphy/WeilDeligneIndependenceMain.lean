import Results.Clauses.EtaleCohomology.Automorphy.WeilDeligneIndependence
import Results.Clauses.GaloisRepresentations.PureRepresentations.Main
import Results.Clauses.LFunctions.Poles.Main


namespace MainClauses.ArithmeticGeometry.Etale

theorem independenceAtEveryPlace : IndependenceAtEveryPlace :=
  independenceAtEveryPlace_of pureMotives.2.2.2.2.1 poles_main.2.2.2.2 Collection.Top.reciprocity.1 LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
    Collection.Top.langlandsGroup.2.2.rootNumber

end MainClauses.ArithmeticGeometry.Etale
