import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.DeepDilation.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l7_dil : ST.splittingComponentDeepDilation (p := p) := ArtinAllFieldsProofs.DeepDilation.main

end ArtinAllFieldsProofs.CrystallinePath
