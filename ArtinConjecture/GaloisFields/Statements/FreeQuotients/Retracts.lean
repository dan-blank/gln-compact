import ArtinConjecture.GaloisFields.Statements.FreeQuotients.Basic
import ArtinConjecture.GaloisFields.Statements.FamilyComplexes.GaloisStableLevels
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
def aK {B : Base} (D : Datum B) (c : Coef B) (n j k : ℕ) : Ideal (LevelWeightDiamondAlgebra D c n) :=
  aFree D c n j ⊔ Ideal.span {(B.p : LevelWeightDiamondAlgebra D c n) ^ k}
end ArtinGalois.Fam
