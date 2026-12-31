import ArtinConjecture.GaloisFields.Families.HidaSeparation.Statements
import ArtinConjecture.GaloisFields.Families.HidaSeparation.Assembly
import ArtinConjecture.GaloisFields.Families.HidaSeparation.SeparationAssembly
import ArtinConjecture.GaloisFields.Families.HidaSeparation.Part02
set_option autoImplicit false

theorem ArtinGalois.Fam.PointSeparation.n_join2_holds : ArtinGalois.Fam.PointSeparation.PointSeparationOfFibreProperties := by
  unfold ArtinGalois.Fam.PointSeparation.PointSeparationOfFibreProperties
  intro h1 h3 h4
  exact ArtinGaloisProofs.PointSeparation.n_join (ArtinGaloisProofs.PointSeparation.separation_of_parts h1 ArtinGaloisProofs.PointSeparation.qs2 h3 h4)
