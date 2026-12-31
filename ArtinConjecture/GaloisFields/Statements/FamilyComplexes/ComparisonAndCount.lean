import ArtinConjecture.GaloisFields.Statements.FamilyComplexes.GaloisStableLevels
import ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
import ArtinConjecture.GaloisFields.Statements.CochainOperators.SamePlaceCommutation
import ArtinConjecture.GaloisFields.Statements.CochainOperators.NebentypusCharacters
import ArtinConjecture.GaloisFields.Statements.CochainOperators.UniformiserCommutation
import ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperators
import ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperatorsLargeLevel
set_option autoImplicit false
namespace ArtinGalois.Fam
def OpsIn2 : Prop := (∀ B : Base, LevelSubgroupOpenCompact (B := B)) ∧ (∀ B : Base, LevelHasTorsionFreeFactor (B := B)) ∧ LevelActionOnCoefficientsExistsAllBases ∧ SphericalHeckeOperatorsExistAllBases ∧ UpOperatorsExistAllBases ∧ HeckeAlgebraOperatorsExistAllBases ∧ PositiveOperatorsExistAllBases ∧
  GaloisActsAtLargeLevel ∧ (∀ B : Base, OperatorsAtDistinctPlacesCommute (B := B)) ∧ SphericalHeckeOperatorsCommute ∧ PositiveOperatorsCommute ∧ UpOperatorsCommuteForUniformisers ∧ (∀ B : Base, Lem5 (B := B))
end ArtinGalois.Fam
