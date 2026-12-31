import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.GenericFibreSmoothness.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem smoothAtPointsOfFormallySmooth : ST.smoothAtPointsOfFormallySmooth (p := p) := fun hE kr hl => ArtinAllFieldsProofs.FormallySmoothPoint.kSmooth_of_hasArtinianLifting hE kr hl

end ArtinAllFieldsProofs.CrystallinePath
