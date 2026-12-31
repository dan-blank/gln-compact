import ArtinConjecture.GaloisFields.AutomorphicForms.Slices.SupportBox
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.Sv.xCnt_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceCountAndMinimum :=
  ⟨ArtinGaloisProofs.SliceMinorEstimates.slCnt, ArtinGaloisProofs.SliceMinorEstimates.slMin_of ArtinGaloisProofs.SliceMinorEstimates.conjStd⟩

theorem ArtinGalois.AutomorphicHeckeAnalysis.Sv.xSup_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceSupportBoundOfUnimodular := fun _ _ => ArtinGaloisProofs.SliceMinorEstimates.sllSup
