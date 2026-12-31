import ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineFamily.Main
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem lemma7a : ST.lemma7a (p := p) := ArtinAllFieldsProofs.FiniteAlgebraDilation.lemma7a_aux

end ArtinAllFieldsProofs.CrystallinePath
