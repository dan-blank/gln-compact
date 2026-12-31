import ArtinConjecture.GaloisFields.AutomorphicForms.Slices.DecayReduction
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.SD.j_holds : ArtinGalois.AutomorphicHeckeAnalysis.SD.J := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SD.J
  intro hP hI
  exact ArtinGaloisProofs.SliceMajorantDecay.slice_decay_of_pieces ArtinGaloisProofs.SliceMajorantDecay.kDom hP hI
