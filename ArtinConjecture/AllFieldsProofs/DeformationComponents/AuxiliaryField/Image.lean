import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.FamilyImage.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l7_image : ST.crystallineFamilyImage (p := p) := ArtinAllFieldsProofs.ClosedGeneratedSubring.main

end ArtinAllFieldsProofs.CrystallinePath
