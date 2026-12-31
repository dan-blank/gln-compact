import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineLiftingRing.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem componentExistence_ring : ST.kisinRingSmoothGenericFibre (p := p) := ArtinAllFieldsProofs.CrystallineLiftingRing.main

end ArtinAllFieldsProofs.CrystallinePath
