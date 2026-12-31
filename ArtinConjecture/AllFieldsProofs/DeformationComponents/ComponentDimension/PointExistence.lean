import ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentDimension
import ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem componentDimension_exists_point : ST.componentHasPoint (p := p) := fun _ _ _ _ X _ _ =>
  by_contra fun h => one_ne_zero (X.dense 1 fun b _ => (h ⟨b⟩).elim)

end ArtinAllFieldsProofs.CrystallinePath
