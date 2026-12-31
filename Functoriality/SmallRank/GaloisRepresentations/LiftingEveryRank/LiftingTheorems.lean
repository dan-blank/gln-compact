import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.LiftingTheorems
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.EllAdicCoefficients
import Functoriality.SmallRank.Assembly.UnitaryGroups.GaloisRepresentations
import Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZero
import Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
import Functoriality.SmallRank.GaloisRepresentations.Patching.Main
import Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.ResidualMain
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedRepresentations
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.FiniteOrderCharacters
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Congruences
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.PairedSystems
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.AutomorphicModule
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CoefficientField
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Crystallinity
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Existence
import Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Purity
section

namespace AutomorphyLifting.E
open AutomorphicTensorProduct.TensorProductFromCohomology
theorem at' : At := attachedPropertiesHalfExponent_holds lifting_first_hypotheses_hold
theorem cgB : T.CongB0 := T.congB0 _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds
theorem taylorWilesSystemExistsEveryRank_holds : T.TaylorWilesSystemExistsEveryRank := sysTMain
structure SpectralCrystallineHypotheses : Prop where
  s : UnitaryTraceFormula.TwistedSpectralExpansion
  c : Crystallinity.CrystallineEvenRankCM
variable (s : SpectralCrystallineHypotheses)
include s
theorem crAll : CrystallineAllRanks := fun k _ _ p _ ι n P r hn => (Nat.even_or_odd n).elim
  (fun h => Crystallinity.crC_of (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s.s) k p ι n P r h hn) fun h => s.c k p ι n P r h
theorem cr : CrystallineWeightZeroEveryRank := crystallineWeightZeroEveryRank_of_crystallineAllRanks (crAll s)
theorem galoisRepresentationExistsEveryRank_holds : GaloisRepresentationExistsEveryRank := galoisRepresentationExistsEveryRank_of_principalSeries (UnitaryTraceFormula.SpectralExpansionConsequences.galW s.s) (UnitaryTraceFormula.SpectralExpansionConsequences.galoisPrincipalSeriesSplit₂ s.s) at'
theorem ud : UnitaryFormsExistEveryRank :=
  unitaryFormsExistEveryRank_of_galoisDefiniteAllForms (galoisRepresentationExistsEveryRank_holds s) (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s.s) UnitaryTraceFormula.seed' (UnitaryTraceFormula.SpectralExpansionConsequences.up s.s) (UnitaryTraceFormula.SpectralExpansionConsequences.down s.s) (UnitaryTraceFormula.SpectralExpansionConsequences.upIrr s.s) (UnitaryTraceFormula.SpectralExpansionConsequences.galDall s.s)
theorem aut : T.AutOf0 := T.autOf0 (galoisRepresentationExistsEveryRank_holds s) _root_.TameTaylorWilesSystems.finIdx (_root_.TameTaylorWilesSystems.uComm _root_.TameTaylorWilesSystems.finIdx) _root_.TameTaylorWilesSystems.jac
  _root_.TameTaylorWilesSystems.T.psi _root_.TameTaylorWilesSystems.T.principalSeriesOfTraces_holds global_property_holds
theorem g4 : CuspFormLocalPropertyEveryRank := cuspFormLocalPropertyEveryRank_of_attachedProperties (ud s) (aut s) AutomorphyLifting.LR.interpolation_holds bf at' lifting_auxiliary_first_holds global_property_holds fieldConstructions_unconditional lifting_auxiliary_third_holds
theorem systemLargePrime_holds : SystemLargePrime := systemLargePrime_of_formsFreeBaseChange (ud s) (aut s) taylorWilesSystemExistsEveryRank_holds (cr s) (g4 s) _root_.TameTaylorWilesSystems.finIdx
  (_root_.TameTaylorWilesSystems.uComm _root_.TameTaylorWilesSystems.finIdx) _root_.TameTaylorWilesSystems.jac _root_.TameTaylorWilesSystems.T.psi at' global_property_holds unitaryCuspSmallCentres_holds _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds
  _root_.TameTaylorWilesSystems.h1 _root_.TameTaylorWilesSystems.ParahoricCharacters.blkIw
theorem congruenceWeightZero_holds : CongruenceWeightZero := cong10_of (ud s) cgB T.out0_holds fieldConstructions_unconditional lifting_auxiliary_first_holds at' (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.psuIw unitaryCuspSmallCentres_holds global_property_holds)
  (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.principalSeriesOfType_of_segG_glob unitaryCuspSmallCentres_holds global_property_holds) _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.congruenceSubgroupTorsionFree_holds global_property_holds
theorem second_lifting_theorem_of_spectral : IharaAvoidanceParahoricEveryRank := iharaAvoidanceParahoricEveryRank_of_tameGal RankTwoModularityLifting.LI.patchMain (systemLargePrime_holds s) PolarisedDeformation.C.copIrr PolarisedDeformation.C.copFlat LR_T_Rw LR_T_fontaineLaffailleIrreducible _root_.TameTaylorWilesSystems.TameRingJordanTypes.tDim
  _root_.TameTaylorWilesSystems.chi _root_.TameTaylorWilesSystems.L.iA _root_.TameTaylorWilesSystems.tameGal PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.dimLe PerfectRingCohomology.dimEq
theorem tower_descent : TowerDescentEveryRank := towerDescentEveryRank_of_wtOps lifting_first_hypotheses_hold (galoisRepresentationExistsEveryRank_holds s) at' lifting_auxiliary_third_holds fieldConstructions_unconditional (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal))
theorem automorphy_lifting_split : LiftB := liftB_of_attachedPropertiesHalfExponent (second_lifting_theorem_of_spectral s) (congruenceWeightZero_holds s) (tower_descent s) (galoisRepresentationExistsEveryRank_holds s) potentiallyIwahoriLevel_holds bf tw DworkFamily.T.grothendieckQuasiUnipotence_holds DworkFamily.T.ju
  _root_.TameTaylorWilesSystems.tameGal at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
end AutomorphyLifting.E
end
