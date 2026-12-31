import ArtinConjecture.SolubleLayers.Core.Chain
import ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.OrdinaryLine
import ArtinConjecture.SolubleLayers.AutomorphicForms.ClozelRationality.Franke
import ArtinConjecture.SolubleLayers.AutomorphicForms.BottomDegreeCohomology.FlathIsomorphism
import ArtinConjecture.SolubleLayers.AutomorphicForms.BottomDegreeCohomology.HarmonicPairing
import ArtinConjecture.GaloisFields.PadicGroups.SmoothRepresentations.Admissibility
import ArtinConjecture.GaloisFields.AutomorphicForms.CohomologicalWeights.Sigma
import ArtinConjecture.GaloisFields.AutomorphicForms.CohomologicalWeights.UnramifiedPlaces
import ArtinConjecture.GaloisFields.RepresentationTheory.Burnside.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.Model
import ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.RepresentingMapUnique
import ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.Surjectivity
import ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.Eigenclasses
import ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicSpaces.VanishingStability
import ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicSpaces.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.Inflation
import ArtinConjecture.GaloisFields.AutomorphicForms.CompactEigenclasses.EigensystemAssembly
import ArtinConjecture.GaloisFields.AutomorphicForms.CompactEigenclasses.EigenRepresentatives
import ArtinConjecture.GaloisFields.AutomorphicForms.CompactEigenclasses.CompactRepresentatives
import ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.ProductBoxCondition
import ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicEigenvectors.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.ColumnIntegrals.Induction
import ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.Main
import ArtinConjecture.GaloisFields.PadicGroups.JacquetEigenspace.Main
import ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.PairsOccur
import ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.GenericTwist
import ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.HarishChandraDual
import ArtinConjecture.GaloisFields.AutomorphicForms.BasicWeight.CentralCharacterValuation
import ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.Integrality
import ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.Integrality
import ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.Main
import ArtinConjecture.GaloisFields.Families.CohomologyLattice.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.SphericalLocalVectors
import ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.GlobalToLocal
import ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.LocalToGlobal
import ArtinConjecture.GaloisFields.Adeles.FourierUniqueness.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.Genericity.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.Genericity.TwistedCharacter
import ArtinConjecture.GaloisFields.AutomorphicForms.Genericity.LocalComponent
import ArtinConjecture.GaloisFields.AutomorphicForms.Genericity.GlobalWhittakerFunctional
import ArtinConjecture.GaloisFields.MeasureTheory.ProductMeasures.SumIndexEquivalence
import ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.HeckeEquivariant
import ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.Nondegenerate
import ArtinConjecture.GaloisFields.Families.Matching.NonEisenstein
import ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerNonvanishing.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.OccurrenceInCohomology.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.OccurrenceInCohomology.GivenDegree
import ArtinConjecture.GaloisFields.AutomorphicForms.TensorDecomposition.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.TensorDecomposition.HypothesesHold
import ArtinConjecture.GaloisFields.Adeles.StandardCharacter.TateCharacter
import ArtinConjecture.GaloisFields.AutomorphicForms.Duality.SelfDual
import ArtinConjecture.GaloisFields.MeasureTheory.ProductMeasures.ShearInvariance
import ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.FixedLine
import ArtinConjecture.GaloisFields.AutomorphicForms.Weights.WeightComparison
import ArtinConjecture.GaloisFields.AutomorphicForms.Weights.Converse
import ArtinConjecture.GaloisFields.AutomorphicForms.Weights.TotalWeightZero
import ArtinConjecture.GaloisFields.AutomorphicForms.FiniteDimensionality.Main
import ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.Ordinary.Hypotheses
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace ArtinSoluble
theorem L.PatchedFamilies.Ord.Line.Partner.l4_proof : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.l4_type _) := by
  chain% [
    ArtinGalois.PrincipalSeriesJacquet.l4Done_holds]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.l4 : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.l4_type _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.l4_proof

theorem L.PatchedFamilies.Ord.Line.Partner.principalSeriesEigenspaceNeZero_proof : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.principalSeriesEigenspaceNeZero_holds _) := by
  chain% [
    ArtinGalois.ParahoricJacquetModule.principalSeriesEigenspaceNeZero_holds₂]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.principalSeriesEigenspaceNeZero₂ : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.principalSeriesEigenspaceNeZero_holds _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.principalSeriesEigenspaceNeZero_proof

theorem L.PatchedFamilies.Ord.Line.Partner.invertiblePartIsoJacquet_proof : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.invertiblePartIsoJacquet_holds _) := by
  chain% [
    ArtinGalois.ParahoricJacquetModule.parahoricEigenspaceFinite_holds, ArtinGalois.ParahoricJacquetModule.invertiblePartIsoJacquetOfAdmissible_holds, ArtinGalois.ParahoricJacquetModule.jacAdm_holds]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.invertiblePartIsoJacquet₂ : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.invertiblePartIsoJacquet_holds _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.invertiblePartIsoJacquet_proof

theorem L.PatchedFamilies.Ord.Line.Partner.twistedLocalIntegrality_proof : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.twistedLocalIntegrality_holds _) := by
  chain% [
    ArtinSoluble.X.Clozel.frN, ArtinSoluble.X.F3.harmonicCochain_flath_isomorphism, ArtinSoluble.X.F3.harmonic_compactSupport_pairing, ArtinGalois.HarmonicCochainModel.classMapClausesForAll_holds,
    ArtinGalois.HarmonicCochainModel.classMapOfSphericalEigenAnyLevel_holds, ArtinGalois.HarmonicCochainModel.eigenclassHarmonicOfParts_holds, ArtinGalois.HarmonicCochainModel.harmonicSurjectiveOfParts_holds, ArtinGalois.HarmonicCochainModel.lowDegreeHarmonicVanishing_holds,
    ArtinGalois.HarmonicCochainModel.c3stab_holds, ArtinGalois.HarmonicCochainModel.harmonicDegreeOfParts_holds, ArtinGalois.HarmonicCochainModel.inflationComparison_holds, ArtinGalois.HarmonicCochainModel.core2Of3_holds,
    ArtinGalois.HarmonicCochainModel.cptEigRep_holds, ArtinGalois.HarmonicCochainModel.cptRepOf_holds, ArtinGalois.HarmonicCochainModel.eigX3_holds, ArtinGalois.HarmonicCochainModel.levConjH_holds,
    ArtinGalois.HarmonicCochainModel.nonEisM_holds, ArtinGalois.HarmonicCochainModel.harmonicCochain_eigenvectors_holds, ArtinGalois.HarmonicCochainModel.wtZero2_holds, ArtinGalois.HarmonicCochainModel.modelPart_finiteDimensional_holds,
    ArtinGalois.CuspidalCohomologyInputs.coefficientModuleIsAlgebraic_holds, ArtinGalois.CuspidalCohomologyInputs.regularAlgebraicModelOfHasWeight_holds, ArtinGalois.CuspidalCohomologyInputs.cuspidal_eigensystem_not_sum, ArtinGalois.CuspidalCohomologyInputs.cuspidalCohomologyInputsAll_holds,
    ArtinGalois.CuspidalOccurrence.burnsideSubalgebraEqTop_holds, ArtinGalois.CuspidalOccurrence.fixLocX_holds, ArtinGalois.CuspidalOccurrence.fixLoc_holds, ArtinGalois.CuspidalOccurrence.fixVec_holds,
    ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds, ArtinGalois.CuspidalOccurrence.levConj_holds, ArtinGalois.CuspidalOccurrence.locEx_holds, ArtinGalois.CuspidalOccurrence.locIrr_holds,
    ArtinGalois.CuspidalOccurrence.occurrenceOfLevelConjugation_holds, ArtinGalois.CuspidalOccurrence.occurrenceInLowestDegreeOfSome_holds, ArtinGalois.CuspidalOccurrence.cuspidalDescriptionOfOccurrence_holds, ArtinGalois.CuspidalOccurrence.sphLine_holds,
    ArtinGalois.CuspidalOccurrence.cuspFormWeightCompatibility_holds, ArtinGalois.CuspidalOccurrence.wtConv_holds, ArtinGalois.Fam.Intg.latFin_holds, ArtinGalois.Fam.centralCharacterIntegral_holds,
    ArtinGalois.Fam.eigenvalueIntegralOfLattice_holds, ArtinGalois.Fam.twistedIntegralityOfIntegrality_holds, ArtinGalois.Fam.integralityOfCentralAndEigenvalue_holds, ArtinGalois.ArchimedeanStandardDatum.psiN_holds,
    ArtinGalois.ArchimedeanStandardDatum.wignerLemmaHarmonicForms_holds, ArtinGaloisProofs.c1.modelExistsIntegralLevel_of_wtZero2]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.twistedLocalIntegrality₂ : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.twistedLocalIntegrality_holds _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.twistedLocalIntegrality_proof

theorem L.PatchedFamilies.Ord.Line.Partner.gk_dual_holds_aux : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.gelfandKazhdanDuality_holds _) := by
  chain% [
    ArtinGalois.Fam.gKDual_holds]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.gk_dual_holds : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.gelfandKazhdanDuality_holds _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.gk_dual_holds_aux

theorem L.PatchedFamilies.Ord.Line.Partner.genIn_proof : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genIn_type _) := by
  chain% [
    ArtinGalois.F3G.genLoc_holds, ArtinGalois.F3G.genOf_holds, ArtinGalois.F3G.genTwist_holds, ArtinGalois.F3G.psiW_holds,
    ArtinGalois.F3G.selfDual_holds, ArtinGalois.GlobalWhittakerIntegral.cuspI_holds, ArtinGalois.GlobalWhittakerIntegral.eqOf_holds, ArtinGalois.GlobalWhittakerIntegral.fourier_uniqueness_holds,
    ArtinGalois.GlobalWhittakerIntegral.adelicQuotientIntegralBasics_holds, ArtinGalois.GlobalWhittakerIntegral.linI_holds, ArtinGalois.GlobalWhittakerIntegral.whittakerNeZeroOfFourierUniqueness_holds, ArtinGalois.GlobalWhittakerIntegral.nonDeg_holds,
    ArtinGalois.GlobalWhittakerIntegral.shearI_holds, ArtinGaloisProofs.GlobalWhittakerFunctional.glob_of]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genIn : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genIn_type _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genIn_proof

theorem L.PatchedFamilies.Ord.Line.Partner.genTw_proof : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genTw_type _) := by
  chain% [
    ArtinGalois.Fam.genTw_holds]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genTw : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genTw_type _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genTw_proof

end ArtinSoluble
