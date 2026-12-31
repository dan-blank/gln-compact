import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Component
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.ProductOfFamilies.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem prodFam : ST.prodFam (p := p) := fun {_} X hX I _ => ArtinAllFieldsProofs.ProductOfFamilies.main X hX I

end ArtinAllFieldsProofs.CrystallinePath
