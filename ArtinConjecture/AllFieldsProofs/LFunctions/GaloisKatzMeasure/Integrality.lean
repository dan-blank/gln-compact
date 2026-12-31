import ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.StandardData
import ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AbelianisedFunctions
set_option autoImplicit false

theorem ArtinAllFieldsProofs.Z.G.hSIntegralAll_holds : ArtinAllFieldsProofs.Z.G.KatzMeasureIntegralAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.KatzMeasureIntegralAllPrimes
  intro p _
  exact ArtinAllFieldsLemmas.KatzIntegralRiemannSums.main p (ArtinAllFieldsProofs.Z.G.stdOfBaseAll_holds p)
