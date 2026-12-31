import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.GradedRing.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l8grade : ST.l8grade (p := p) := ArtinAllFieldsProofs.CompletedGradedRing.grade

end ArtinAllFieldsProofs.CrystallinePath
