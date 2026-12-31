import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.TriangularCrystalline.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l8crys : ST.l8crys (p := p) := ArtinAllFieldsProofs.TriangularFamilyCrystalline.l8crys

end ArtinAllFieldsProofs.CrystallinePath
