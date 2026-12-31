import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineFamilyConclusion.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l7_d : ST.splittingComponentIsFamily (p := p) := ArtinAllFieldsProofs.PointDescent.main

end ArtinAllFieldsProofs.CrystallinePath
