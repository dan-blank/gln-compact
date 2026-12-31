import ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.WeightAndLatticeChoice.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem divisibleWeightExists : ST.divisibleWeightExists (p := p) := ArtinAllFieldsProofs.WeightLatticeChoice.main

end ArtinAllFieldsProofs.CrystallinePath
