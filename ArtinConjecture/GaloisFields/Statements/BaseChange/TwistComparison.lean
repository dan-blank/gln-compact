import ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MainTheoremsReduction
import ArtinConjecture.GaloisFields.Statements.BaseChange.ParameterComparison
import ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
import ArtinConjecture.GaloisFields.Statements.MainTheorems.Implications
set_option autoImplicit false
namespace ArtinGalois.GaloisBaseChangeReductions
open ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.AutomorphicParameterComparison
def GaloisInducibilityReduction : Prop := Base → SingleFormBaseChange → BEnd.TheoremB0_3' → GaloisInducibilityHypothesis
def BaseHypothesisOfGaloisHypothesis : Prop := Main → Base → GaloisInducibilityHypothesis → InductionHypothesisOverRat
def StrongArtinGaloisReduction : Prop := Main → Base → Ops → MonoFun → FunGam → FunSum → ParameterEqOfGammaFactorEq → ExactOf → StrongArtinOfHypothesis → MonomialFactorComparison → RestrictedInductionAutomorphic → WeakInductionExists → GaloisInducibilityHypothesis → InducibleGaloisBaseChange → StrongArtinBaseChangeGalois
def RamanujanRationalReduction : Prop := Lent → FamilyExistenceComparison → RamanujanRealPlaceRational
def MainTheoremOfGaloisCase : Prop := Lent → Main → Ops → TopJ.EmbeddingInAlgebraicClosure → StrongArtinTransfer → InductionBaseChangeTransfer → StrongArtinBaseChangeGalois → (Top.ArtinAll ∧ Top.DedekindAll) → TopX.MainTheoremsAbstractFields
end ArtinGalois.GaloisBaseChangeReductions
