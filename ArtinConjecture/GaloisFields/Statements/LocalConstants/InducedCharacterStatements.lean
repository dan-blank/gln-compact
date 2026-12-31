import ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MainTheoremsReduction
import ArtinConjecture.GaloisFields.Statements.BaseChange.ParameterComparison
import ArtinConjecture.GaloisFields.Statements.Hypotheses.DeligneLocalConstants
set_option autoImplicit false
namespace ArtinGalois.LocalConstantInductionReductions
open ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.AutomorphicParameterComparison
def InductionLemmaOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → MackeyF → FunGam → FunSum → ParameterEqOfGammaFactorEq → IndChar → L2c → InducibleCompositumStep
def AuxiliaryLemmaOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → FunGam → FunSum → ParameterEqOfGammaFactorEq → L2c
def NIndChar : Prop := DeligneLocalConstants.Loc → Main → Base → InductionHypothesisOverRat → Ops → MonoFun → FunGam → FunSum → SmallIsoOfTraceEq → ParameterEqOfGammaFactorEq → StrongArtinOfHypothesis → MonomialFactorComparison → IndChar
def WeakInductionExistsReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → UnramifiedConstituentsMatch → RestrictedInductionAutomorphic → BaseChangeFibresFinite → WeakInductionExists
def ParameterMatchOfLocalConstants : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → FunGam → FunSum → ParameterEqOfGammaFactorEq → UnramifiedParameterMatch
def CuspidalAEReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → MonoFun → FunGam → FunSum → ParameterEqOfGammaFactorEq → IsVirtualSumOfLayers → CuspidalAlmostEverywhere
def SingleFormBaseChangeReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → UnramifiedParameterMatch → FieldTowers.A01' → SingleFormBaseChange
def NSmall : Prop := DeligneLocalConstants.Loc → Lent → FamilyExistenceComparison → SmallSum
def NSplitEx : Prop := DeligneLocalConstants.Loc → Lent → FamilyOperationsComparison → SplitEx
def NComp : Prop := DeligneLocalConstants.Loc → Lent → FamilyExistenceComparison → Comp
def NCompTw : Prop := DeligneLocalConstants.Loc → Lent → FamilyExistenceComparison → CompTw ∧ CompOne
def NDetInd : Prop := DeligneLocalConstants.Loc → Main → Base → DetInd
def NormCharacterOfLocalConstants : Prop := DeligneLocalConstants.Loc → Lent → FamilyOperationsComparison → NormChar
def NOne : Prop := DeligneLocalConstants.Loc → Lent → FamilyOperationsComparison → One
def ClassFieldTheoryOfLocalConstants : Prop := DeligneLocalConstants.Loc → Lent → FamilyExistenceComparison → GlobalClassFieldTheory₂
def GlobalizationOfLocalConstants : Prop := DeligneLocalConstants.Loc → Lent → Brauer → GlobalClassFieldTheory₂ → IdeleClassCharacterExtension → FamilyExistenceComparison → Glob
end ArtinGalois.LocalConstantInductionReductions
