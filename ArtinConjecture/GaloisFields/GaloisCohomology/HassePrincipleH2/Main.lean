import ArtinConjecture.GaloisFields.GaloisCohomology.HassePrincipleH2.Cases
set_option autoImplicit false

theorem ArtinGalois.BNodes9.hassePrincipleH2OfBrauerTwo_holds : ArtinGalois.BNodes9.HassePrincipleH2OfBrauerTwo := by
  unfold ArtinGalois.BNodes9.HassePrincipleH2OfBrauerTwo
  exact ArtinGaloisProofs.RestrictionInjectiveH2.two_case
