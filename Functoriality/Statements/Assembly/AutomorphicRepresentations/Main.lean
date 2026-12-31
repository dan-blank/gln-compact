import Functoriality.Statements.Assembly.AutomorphicRepresentations.Functoriality
import Functoriality.Statements.AutomorphicForms.IsobaricSums.CapelliParabolic
import Functoriality.Statements.Assembly.LocalLanglands.Main
import Functoriality.Statements.Assembly.AdmissibleFields.Main
import Functoriality.Statements.ArchimedeanParameters.CuspFormParameter
import Functoriality.Statements.Assembly.LocalGlobal.Main
import Functoriality.Statements.AutomorphicForms.Parameters.InducedQuotient
import Functoriality.Statements.AutomorphicForms.Parameters.TemperedInfinitePlace
import Functoriality.Statements.AutomorphicRepresentations.GaloisParameterUniqueness
import Functoriality.Statements.CentreFiniteness.Defs
import Functoriality.Statements.CentreFiniteness.PlaceCharacters
import Functoriality.Statements.CentreFiniteness.LieDerivativeCoordinates
import Functoriality.Statements.CentreFiniteness.FiltrationSymbols
import Functoriality.Statements.CentreFiniteness.InvariantPolynomials
import Functoriality.Statements.CentreFiniteness.ProductSymbols
import Functoriality.Statements.CentreFiniteness.RealFormZariskiDensity
import Functoriality.Statements.CentreFiniteness.SymmetricInvariants
import Functoriality.Statements.PadicGroups.LocalLanglands.EssentiallySquareIntegrable
import Functoriality.Statements.Statements.LocalLanglands.HarrisTaylorLocalFields
import Functoriality.Statements.Assembly.CompletedLFunctions.Main
namespace AutomorphicRepMainTheorems
theorem functorialityOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → AutomorphicRepresentation.Functoriality := AutomorphicRepresentation.functorialityOf
theorem checksOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → AutomorphicRepresentation.AllChecks := AutomorphicRepresentation.allChecksOf
theorem checks3Of : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → AutomorphicRepresentation.TemperednessAndRigidity := fun hG =>
  ⟨AutomorphicRepComparison.tTi (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) CyclicBaseChange.V.l2_converse_at_infinity, AutomorphicRepComparison.tGu WeilDeligneDictionary.gExt, AutomorphicRepComparison.tQr (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG)⟩
theorem localLanglandsOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → LocalCorrespondence.LLC ∧ LocalCorrespondence.Checks ∧ LocalCorrespondence.Harmonic ∧ LocalCorrespondence.Further ∧ LocalLanglandsLocalField.LocalLanglandsCorrespondence₅ := LocalCorrespondence.llc_all_of_GA1
theorem cuspidality_of_assumption : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → TransferCuspidality.Main ∧ TransferCuspidality.Extra ∧ TransferCuspidality.R.Main := TransferCuspidality.allG
theorem conductorsOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → WeilDeligneDictionary.Main ∧ WeilDeligneDictionary.Conductors ∧ WeilDeligneDictionary.Levels := fun hG =>
  have e := WeilDeligneDictionary.everything (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
  ⟨e.1, e.2.1, e.2.2.1⟩
theorem lFunctionsOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → CompletedLFunctionResults.Main := CompletedLFunctionResults.completedLFunctions_main
theorem parameters : ArchimedeanLanglandsParameter.ArchimedeanReciprocityForForms ∧ ArchimedeanLanglandsParameter.ArchimedeanReciprocityForReps := ⟨ArchimedeanWeilGroup.mainForm, ArchimedeanWeilGroup.mainRep⟩
theorem functoriality : AutomorphicRepresentation.Functoriality := functorialityOf ModusPonensForm.ga1
theorem checks : AutomorphicRepresentation.AllChecks := checksOf ModusPonensForm.ga1
theorem checks3 : AutomorphicRepresentation.TemperednessAndRigidity := checks3Of ModusPonensForm.ga1
theorem localLanglands : LocalCorrespondence.LLC ∧ LocalCorrespondence.Checks ∧ LocalCorrespondence.Harmonic ∧ LocalCorrespondence.Further ∧ LocalLanglandsLocalField.LocalLanglandsCorrespondence₅ := localLanglandsOf ModusPonensForm.ga1
theorem cuspidality : TransferCuspidality.Main ∧ TransferCuspidality.Extra ∧ TransferCuspidality.R.Main := cuspidality_of_assumption ModusPonensForm.ga1
theorem conductors : WeilDeligneDictionary.Main ∧ WeilDeligneDictionary.Conductors ∧ WeilDeligneDictionary.Levels := conductorsOf ModusPonensForm.ga1
theorem lFunctions : CompletedLFunctionResults.Main := lFunctionsOf ModusPonensForm.ga1
end AutomorphicRepMainTheorems
