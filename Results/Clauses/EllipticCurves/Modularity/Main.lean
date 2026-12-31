import Results.Clauses.EllipticCurves.Modularity.Assembly
import Results.Clauses.EllipticCurves.Modularity.TateModuleComparison
import Results.Clauses.EllipticCurves.Modularity.PotentiallyGoodReduction
import Results.Clauses.EllipticCurves.Modularity.BadReduction
import Results.Clauses.EllipticCurves.Modularity.ArtinConductor
import Results.Clauses.EllipticCurves.Modularity.HodgeTateWeights
import Results.Clauses.EllipticCurves.Modularity.EulerProduct
import Results.Clauses.EllipticCurves.Modularity.OverRationals
import Results.Clauses.LFunctions.Varieties.Main


namespace MainClauses.ArithmeticGeometry.Elliptic

theorem result : Result :=
  have h := modularity_of st_bridge st_away st_bad st_conductor st_hodge st_series Variety.result.2.2.2.2 poles_main.2.2.2.2 poles_main.2.1
    Collection.Top.reciprocity.1 LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal Collection.Top.langlandsGroup.2.2.rootNumber TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds
  ⟨h, st_rational h⟩

end MainClauses.ArithmeticGeometry.Elliptic
