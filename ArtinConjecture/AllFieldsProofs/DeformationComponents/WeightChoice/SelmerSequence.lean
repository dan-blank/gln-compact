import ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.NoetherianSelection.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem subsequenceSelection : ST.subsequenceSelection (p := p) := ArtinAllFieldsProofs.NoetherianSelection.main

end ArtinAllFieldsProofs.CrystallinePath
