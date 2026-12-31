import ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.BasePointFamily.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem crystallineFamilyExistence_holds : ST.crystallineFamilyExistence (p := p) := ArtinAllFieldsProofs.SimultaneousPreimages.basePointFamily_of lemma7a

end ArtinAllFieldsProofs.CrystallinePath
