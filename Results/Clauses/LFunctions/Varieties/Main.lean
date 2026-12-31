import Results.Clauses.LFunctions.Varieties.Assembly
import Results.Clauses.EtaleCohomology.Automorphy.WeilDeligneIndependenceMain
import Results.Clauses.LFunctions.SerreFactors.PolesConductorMain
import PadicHodgeTheory.DeRham.Global.Main
import Reciprocity.FontaineMazur.WeightMonodromy


namespace MainClauses.ArithmeticGeometry.Variety

theorem result : Result :=
  ⟨pureMotives.1, pureMotives.2.1, pureMotives.2.2.1,
    hasseWeilSerre_of Etale.weilConjectures Etale.independenceAtEveryPlace pureMotives.2.2.2.2.1 serreFactorsAreAutomorphic artinConductor poles_main.2.1
      FontaineMazurTheory.weightMonodromyForPureRepresentations ReciprocityAllWeights.EtaleCohomologyOfVarieties.WeightMonodromyCohomology.pureAtAllPlaces LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal,
    arithmetic_of GlobalDeRham.arithmeticRepresentationsAreDeRham pureMotives.2.2.2.1 serrePolesOfExact artinConductor isobaricReciprocity⟩

end MainClauses.ArithmeticGeometry.Variety
