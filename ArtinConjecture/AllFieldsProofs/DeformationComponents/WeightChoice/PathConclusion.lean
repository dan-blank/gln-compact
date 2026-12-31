import ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.OrdinaryPath.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem join : ST.join (p := p) := ArtinAllFieldsProofs.ResiduallyTrivialTowers.join_main

end ArtinAllFieldsProofs.CrystallinePath
