import ArtinConjecture.GaloisFields.Statements.FamilyComplexes.ComparisonAndCount
import ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
set_option autoImplicit false
namespace ArtinGalois.Fam
instance canSpec : CanP := ⟨fun B D c 𝔊 => ∃ (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), C.Spec2 W0 ∧ 𝔊 = C.loci⟩
def CanonExN : Prop := InterpolatingComplexExists → WeylDataExist → @CanonEx canSpec
end ArtinGalois.Fam
