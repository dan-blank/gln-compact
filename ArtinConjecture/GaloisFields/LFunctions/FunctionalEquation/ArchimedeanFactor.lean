import ArtinConjecture.GaloisFields.Statements.RankinSelberg.FunctionalEquation
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.feC

lemma gammaProduct_eq_prod_complexGamma (μ : Multiset ℂ) (u : ℂ) :
    ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u = (μ.map fun m => Gammaℂ (1 / 2 + u + m)).prod := by
  unfold ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct
  congr 1

end ArtinGaloisProofs.feC
