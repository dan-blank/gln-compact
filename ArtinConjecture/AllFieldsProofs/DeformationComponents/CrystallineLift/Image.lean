import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.UniversalFamilyImage.Image
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l8image : ST.l8image (p := p) := LocalPQuotientGenerators.l8image

end ArtinAllFieldsProofs.CrystallinePath
