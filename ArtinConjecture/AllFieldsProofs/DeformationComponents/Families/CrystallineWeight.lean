import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.DualCrystallinePeriods.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem atCrystallinePoint : ST.atCrystallinePoint (p := p) := ArtinAllFieldsProofs.DualCrystallineWeights.main

end ArtinAllFieldsProofs.CrystallinePath
