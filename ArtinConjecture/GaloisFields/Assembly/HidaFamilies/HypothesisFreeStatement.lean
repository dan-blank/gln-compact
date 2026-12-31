import ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Main
import ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterStatements
import ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.Defs
import ArtinConjecture.GaloisFields.Families.Statements.LevelSets
import ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Statement
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
set_option autoImplicit false
namespace ArtinGalois.Fam.FAsmB
open ArtinGalois.Fam

structure Lend : Prop where
  uniqueComplexParameter : UniqueComplexParameter₂
  baseChangeInfinity : BaseChangeAtInfinityOfMultOne
  cenParC : F8B_hk2.CenParC
  parC1 : F8B_hk2.HeckeCharComplexParameter
  normA : F8B_hk2.IdeleNormProperties
  isotypicOfSameSpace₂ : F8B_lev.IsotypicOfSameSpace
  levDn : F8B_lev.LevDn
  levUp : F8B_lev.LevUp
  nInRat : N_InRat

def AutomorphicInputsOfKnown : Prop := ∀ [CanP], Lend → AutomorphicInputsOfLocalLanglands
def AxisWeightMapOfAutomorphicInputs : Prop := ∀ [CanP], AutomorphicInputs → AxisWeightMapUnique
def BasicConclusionOfAutomorphicInputs : Prop := ∀ [CanP], F8B_hk2.CenParC → AutomorphicInputs → ComplexFreeFamilyTheorems
end ArtinGalois.Fam.FAsmB
