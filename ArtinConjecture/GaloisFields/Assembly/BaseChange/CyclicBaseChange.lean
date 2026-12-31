import ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.SupercuspidalityMultiplicity
import ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.EllipticSupercuspidal
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.EllipticPrimeRank.ellipticSupercuspidalAllRanks_holds : ArtinGalois.EllipticPrimeRank.EllipticSupercuspidalAllRanks := by
  unfold ArtinGalois.EllipticPrimeRank.EllipticSupercuspidalAllRanks
  intro n _ x e σ h
  exact ArtinGaloisProofs.EllipticImpliesSupercuspidal.main σ e h
