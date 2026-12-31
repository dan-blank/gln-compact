import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.TowerPoint.Point
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l5a_point : ST.frobeniusPolynomialShiftedPowerPoint (p := p) :=
  fun C w 𝒦 _ h𝒦 E π j _ h0 hπ j1 hσ =>
    ArtinAllFieldsProofs.TowerPoint₂.point C w 𝒦 h𝒦 E π j h0 hπ j1 hσ

end ArtinAllFieldsProofs.CrystallinePath
