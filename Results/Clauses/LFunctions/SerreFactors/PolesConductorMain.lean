import Results.Clauses.LFunctions.SerreFactors.Main
import Results.Clauses.LFunctions.SerreFactors.Poles
import Results.Clauses.LFunctions.SerreFactors.Conductor
import Results.Clauses.LFunctions.Poles.Main
import Functoriality.SmallRank.EllipticCurves.Conductor.LevelEqualsConductor

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry

theorem serrePolesOfExact : SerrePolesOfExact :=
  Factor.polesOfExact Factor.away Factor.involution Factor.embeddings Factor.unique LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
    Collection.Top.langlandsGroup.2.2.rootNumber poles_main.2.1 poles_main.2.2.2.2

theorem artinConductor : ArtinConductor := Factor.conductor TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds

end MainClauses.ArithmeticGeometry
