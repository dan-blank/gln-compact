import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.RootsWellDefined.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l5_roots : ST.frobeniusRootsUniqueUpToOrder (p := p) := ArtinAllFieldsProofs.RepresentationRootsUnique.main

end ArtinAllFieldsProofs.CrystallinePath
