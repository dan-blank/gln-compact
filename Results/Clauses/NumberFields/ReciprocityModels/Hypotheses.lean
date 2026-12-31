import Results.Clauses.NumberFields.ReciprocityModels.Steps
import Results.Clauses.AutomorphicForms.Transfer.Main
import Results.Clauses.GaloisRepresentations.Artin.Main
import Results.Clauses.AutomorphicForms.IsobaricReciprocity.Main
import Results.Clauses.LFunctions.RankinSelberg.Main
import Functoriality.Statements.Assembly.AutomorphicRepresentations.Functoriality
import Functoriality.Statements.Assembly.CompletedLFunctions.Main
import Functoriality.Statements.LFunctions.ArtinLFunctions.DirichletCharacter


theorem MainClauses.ArithmeticGeometry.Model.inputs : MainClauses.ArithmeticGeometry.Model.ReciprocityModelsHypotheses :=
  have g := UnitarySimilitudeShimura.galoisRepWeightZeroUnitary_of_cohomology LocalLanglandsCorrespondence.Top.coh
  ⟨AutomorphicRepComparison.automorphicHypotheses_of_assumption g, AutomorphicRepresentation.mainOf g, AutomorphicRepComparison.checks, AutomorphicRepComparison.relUnique, AutomorphicRepComparison.models, CompletedLFunctionResults.completedLFunctions_main g, CompletedLFunctionResults.complementsG g, words, poles_main, pairs, grand_riemann_hypothesis_holds, transfers_holds, artin_correspondence_holds,
    isobaricReciprocity, Collection.Top.langlandsGroup.2.2⟩
