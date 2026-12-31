import ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.TameExtension
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.ResiduallyTrivialRestriction.GaloisTameExtension
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem tamePoint_tame_vanishing : ST.plainTowerTrivializesBoundedOrder (p := p) := fun 𝒦₁ h1 B => ArtinAllFieldsProofs.TameResiduallyTrivialRestriction.tame_kill 𝒦₁ h1 B

end ArtinAllFieldsProofs.CrystallinePath
