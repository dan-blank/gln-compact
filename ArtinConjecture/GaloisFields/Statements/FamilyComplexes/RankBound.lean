import ArtinConjecture.GaloisFields.Statements.LevelComparison.SymmetricOperators
import ArtinConjecture.GaloisFields.Statements.LevelComparison.Hypotheses
import ArtinConjecture.GaloisFields.Statements.FamilyComplexes.FiniteLevelAndLimit
set_option autoImplicit false
namespace ArtinGalois.Fam
def DirectSummandOfParts : Prop := ResCorOfGaloisPermutation → DirectSummandOfUniformizers → ResCorIdentityOfNormalized → OpsIn2 → GalStabIn → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → PermUniqEx → OpenFin → UOperatorUniformizerChange →
  GaloisConjugationOfOperators → LevelCohomologyFiniteLength → ResCorCommutesNormalized → HeckeHom → LocBridge2 → IdPhi → LevelZeroDirectSummand
def RankBoundOfLevelZeroSummand : Prop := LevelZeroDirectSummand → RkBd
end ArtinGalois.Fam
