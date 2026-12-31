import ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.EllipticComponents
set_option autoImplicit false

open ArtinGaloisProofs.ThetaSpectralExpansion in
theorem ArtinGalois.AutomorphicHeckeAnalysis.Sp.xCc_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sp.XCc :=
  fun hsupp hSch hEll hSL hST hCS _ hSC hU =>
    ⟨cc_of hSC (thetaUnipotentAverageVanishing_of hsupp hSch hEll hSL hST hCS hU), fun hB hI =>
      thetaTranslateAdmissible_of (thetaTranslateCuspidal_of (thetaCuspidalityAnalytic_of hU hB (cc_of hSC (thetaUnipotentAverageVanishing_of hsupp hSch hEll hSL hST hCS hU)) hI) hSC)⟩
