import ArtinConjecture.AllFields.EveryField.Assembly.Main
import ArtinConjecture.AllFields.EveryField.Automorphy.Proportion
namespace ArtinAllFields.EF

theorem main_theorems_of_automorphyLifting_input (I : ∀ (p : ℕ) [Fact p.Prime], EveryFieldAutomorphy.Input p) : ArtinGalois.Head.Main ∧ EF.Head :=
  Top.main (EveryFieldAutomorphy.proportion I)

end ArtinAllFields.EF
