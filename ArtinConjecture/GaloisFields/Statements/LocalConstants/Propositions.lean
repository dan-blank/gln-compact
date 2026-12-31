import ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MainTheoremsReduction
import ArtinConjecture.GaloisFields.Statements.BaseChange.ParameterComparison
import ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.OftenGood
import ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
import Functoriality.SmallRank.Statements.SolubleTransfers.TensorProducts
set_option autoImplicit false
namespace ArtinGalois.EN
open ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.AutomorphicParameterComparison
def InnerProductOfAdjoint : Prop := Adj → IsSemidefiniteInnerProduct
def StrongMultiplicityOneReduction : Prop := Orth → LuoRudnickSarnakExponentBound → Adj → VirtualStrongMultiplicityOne
def NTowers : Prop := Towers
def NMackey : Prop := Mackey
def TowerBaseChangeReduction₂ : Prop := Main → WeakTransferIffDataEq → VirtualStrongMultiplicityOne → NearPar → TowerBaseChangeInduction
def NTowOne : Prop := Main → WeakTransferIffDataEq → InducedDatumApproximation.Tw → NearPar → TowOne
def NMarkers : Prop := GrunwaldWangPrimeDegree → HeckeCharacterRankOneForm → Markers
def NDeep : Prop := Dens → HeckeCharacterRankOneForm → Deep
def NAdapt : Prop := Dens → Main → Base → Adapt
def InducedEqOfPairZeroReduction : Prop := Main → Base → TemperedAtUnramifiedPlaces → Landau → Orders → Approx → Limit → Moments → TwistedNonvanishingTowers₂.TowerMembersOftenGood → TwistedNonvanishingTowers₂.InducedOftenGoodPrimeRank → TwistedNonvanishingTowers₂.GoodEnlarge' → InducedContinuationUnderHyp → InducedEqOfPairZeroUnderHyp
def PositiveConstituentReduction : Prop := Main → Base → Orders → InducedContinuationUnderHyp → InducedEqOfPairZeroUnderHyp → PositiveConstituentUnderHyp
def NOpsEx : Prop := LocalCorrespondence.LLC → OpsEx
def NOpsKeep : Prop := Main → Base → OpsEx → DetInd → OpsKeep
def NOpsProj : Prop := LocalCorrespondence.LLC → OpsProj
def ArtinOperationsReduction : Prop := Main → Base → OpsEx → ArtinFamiliesStable
def NMackeyF : Prop := LocalCorrespondence.LLC → MackeyF
def NDetEq : Prop := Main → Base → DetEq
def LocalParameterPropositionReduction : Prop := Main → Base → WeakInductionBaseChangeTransfer
def NExactOf : Prop := Main → Base → Ops → SmallIsoOfTraceEq → ExactOf
def NBrauerD : Prop := Main → Base → Ops → BrauerD
def MonomialTensorReduction : Prop := Main → Base → Ops → MackeyF → MonomialTensorDual
def ArtinMonomialReduction : Prop := Main → Base → Ops → ArtinFamilyMonomial
def VirtualSumReduction : Prop := Main → Base → Ops → BrauerD → IsVirtualSumOfLayers
def CharacterTwistVirtualSumReduction : Prop := Main → Base → CharacterTwistVirtualSum
def UnramifiedConstituentsReduction : Prop := Main → Base → Ops → MackeyF → Adapt → InducibleCompositumStep → UnramifiedConstituentsMatch
def RestrictedInductionSumReduction : Prop := Main → Base → Ops → CharacterTwistVirtualSum → UnramifiedConstituentsMatch → RestrictedInductionAutomorphic
def BaseChangeFibresReduction : Prop := Main → Base → Ops → UnramifiedConstituentsMatch → RestrictedInductionAutomorphic → BaseChangeFibresFinite
def TensorProductCMReduction : Prop := SolubleTowers.TensorAll → WeakTensorProductExistsCM
def NChars : Prop := Main → Base → Markers → Chars
def NCharInd : Prop := Main → Base → Chars → CharInd
def NCore : Prop := Main → Base → Chars → CharInd → Core
def TowerInducibilityOfTensorProduct : Prop := WeakTensorProductExistsCM → Core → InducedEqOfPairZeroUnderHyp → PositiveConstituentUnderHyp → FieldTowers.A01'
def FinitePlaceComparisonReduction : Prop := Lent → FinitePlaceComparison
def FamilyExistenceComparisonClaim : Prop := FamilyExistenceComparison
def InductionComparisonReduction : Prop := LocalCorrespondence.LLC → InductionRestrictionComparison
def DensityOfCharacterExtension : Prop := IdeleClassCharacterExtension → Dens
def NCycAdm : Prop := Lent → FamilyOperationsComparison → CycAdm
def StrongArtinTransferReduction : Prop := Lent → FamilyOperationsComparison → StrongArtinTransfer
def InductionBaseChangeTransferReduction : Prop := Lent → FamilyOperationsComparison → InductionBaseChangeTransfer
end ArtinGalois.EN
