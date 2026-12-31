import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import ArtinConjecture.AllFieldsProofs.CrystallineLifting.PointResidueFieldsTbfactor.Basic
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem deformationFamily_factor : ST.finiteLocalPointFactorization (p := p) := ArtinAllFieldsProofs.EfLpEfLpTbfactor.main

end ArtinAllFieldsProofs.CrystallinePath
