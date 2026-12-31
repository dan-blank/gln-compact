import ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MainTheoremsReduction
import ArtinConjecture.GaloisFields.Statements.BaseChange.ParameterComparison
import ArtinConjecture.GaloisFields.Statements.Hypotheses.DeligneLocalConstants
import Functoriality.Statements.Statements.LocalLanglands.Consistency
set_option autoImplicit false
namespace ArtinGalois.LocalConstantReductions
open ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.AutomorphicParameterComparison
def GammaQuotientOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → OpsEx → LocalGammaQuotientConstant
def SmallParameterOfLocalConstants : Prop := DeligneLocalConstants.Loc → LocalCorrespondence.LLC → DeligneHenniartStability → SmallParameterNoCommonPole → PolesDetermineSmallParameter → DetEq → LocalGammaQuotientConstant → ParameterEqOfGammaFactorEq
def NCondInd2 : Prop := DeligneLocalConstants.Loc → LocalCorrespondence.LLC → OpsEx → CondInd2
def NFunGam : Prop := DeligneLocalConstants.Loc → LocalCorrespondence.LLC → FunGam
def NSwap0 : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → Deep → FunGam → FunSum → SmallParameterNoCommonPole → ParameterEqOfGammaFactorEq → LocalTwistFactorExchange
def NOpsFE : Prop := DeligneLocalConstants.Loc → LocalCorrespondence.LLC → OpsEx → FunctionalEquationOperations₂
def NFunSum : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → FunSum
def MonomialSmallReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → FunSum → MonomialSmallFunctional
def StrongArtinReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → MonoFun → FunGam → FunSum → SmallIsoOfTraceEq → ParameterEqOfGammaFactorEq → CuspidalAlmostEverywhere → StrongArtinOfHypothesis
def MonomialFactorReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → MonoFun → ParameterEqOfGammaFactorEq → MonomialFactorComparison
def ArtinDedekindReduction : Prop := DeligneLocalConstants.Loc → Main → Base → InductionHypothesisOverRat → Ops → MonoFun → StrongArtinOfHypothesis → Top.ArtinAll ∧ Top.DedekindAll
def TwistComparisonOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → MackeyF → FunGam → FunSum → ParameterEqOfGammaFactorEq → L1c
def NIndFE : Prop := DeligneLocalConstants.Loc → Lent → GammaFactorInductivity
def NSt : Prop := DeligneLocalConstants.Loc → Lent → WeilDeligneDictionary.Conductors → DeligneHenniartStability
def TensorConductorReduction : Prop := DeligneLocalConstants.Loc → Lent → WeilDeligneDictionary.Conductors → TensorConductorBound
def LEpsilonComparisonReduction : Prop := DeligneLocalConstants.Loc → LocalCorrespondence.LLC → FamilyExistenceComparison → LEpsilonFactorComparison
def RankinSelbergFunEqReduction : Prop := DeligneLocalConstants.Loc → Lent → FamilyOperationsComparison → RankinSelbergFamilyFunctionalEq
def NLocConv : Prop := DeligneLocalConstants.Loc → Lent → LocalCorrespondence.Checks → LocConv
def LocalConstantsOfConductors : Prop := Lent → WeilDeligneDictionary.Conductors → LocalCorrespondence.Checks → DeligneLocalConstants.Loc
def OrthogonalityReduction : Prop := Lent → FinitePlaceComparison → FamilyExistenceComparison → Orth ∧ PartialRankinSelbergContinuation
def NNearPar : Prop := Lent → FinitePlaceComparison → FamilyExistenceComparison → NearPar
def LuoRudnickSarnakOfComparison : Prop := Lent → FinitePlaceComparison → FamilyExistenceComparison → LuoRudnickSarnakExponentBound
def TemperednessOfComparison : Prop := Lent → FinitePlaceComparison → FamilyExistenceComparison → TemperedAtUnramifiedPlaces
end ArtinGalois.LocalConstantReductions
