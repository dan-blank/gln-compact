import ArtinConjecture.GaloisFields.Statements.FamilyComplexes.ComparisonAndCount
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
def aFree {B : Base} (D : Datum B) (c : Coef B) (n j : ℕ) : Ideal (LevelWeightDiamondAlgebra D c n) :=
  Ideal.span ({x | ∃ g : WeightGroup D, x = algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O (g ^ (B.p ^ j))) - 1} ∪
    {x | ∃ d : DiamondGroupModPow D n, x = LevelWeightDiamondAlgebra.of D c (d ^ (B.p ^ j)) - 1})
end ArtinGalois.Fam
