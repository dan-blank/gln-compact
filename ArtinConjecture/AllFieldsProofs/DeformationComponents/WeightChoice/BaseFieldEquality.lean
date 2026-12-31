import ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.UnramifiedQuadraticCharacters.SquareRootField
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem k0_eq : ST.k0_eq (p := p) := fun C => ArtinAllFieldsProofs.LubinTateCrystallineCharacter.k0_eq C

end ArtinAllFieldsProofs.CrystallinePath
