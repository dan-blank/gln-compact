import ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.Frobenius
import ArtinConjecture.GaloisFields.Families.DatumExtension.Statements
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitUltrafilterReindexing

theorem frobEx : ArtinGaloisProofs.rks_one.FrobEx := by
  unfold ArtinGaloisProofs.rks_one.FrobEx
  intro k _ P hP
  have := hP
  exact ArtinSoluble.FrobeniusInertiaGalois₂.exists_frob k P

end ArtinGaloisProofs.SplitUltrafilterReindexing
