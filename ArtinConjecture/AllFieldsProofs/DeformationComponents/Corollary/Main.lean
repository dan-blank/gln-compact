import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Corollary
import ArtinConjecture.AllFields.EveryField.Automorphy.LocalPath.Concatenation
import ArtinConjecture.AllFieldsProofs.DeformationComponents.Corollary.GoodPoints
import ArtinConjecture.AllFieldsProofs.DeformationComponents.Corollary.Control
import ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Part03
import ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.ProductFamily
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem cor : ST.cor (p := p) :=
  ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath.PathConcatenation.cor_of cor_good cor_control lemma5b prodFam

end ArtinAllFieldsProofs.CrystallinePath
