import ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureComparison
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
def XBr : Prop := SpectralMeasureNoShiftsEmbedded → BilinearSpectralMeasure → ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (u α κ : RamanujanSelberg.G k r → ℂ)
  (ν : Measure (Dat k)) (d : Dat k → ℂ) (ν' : Measure (Dat k)) (d' : Dat k → ℂ),
  Z.Unr Sg → Z.InPoincareClosure Sg u → IsAdelicTestFunction₂ Sg α → Z.L2 Sg κ →
  (∀ w, Z.L2 Sg w → Z.WhittakerCoefficientAt (Z.R α w) 1 = ∫ g in Z.D, w g * star (κ g) ∂Z.μ) →
  Z.IsMixedSpectralMeasure Sg u κ ν d → Z.IsWhittakerSpectralMeasure Sg (Z.R α u) ν' d' → ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G → ∫ x, G x * d x ∂ν = ∫ x, G x * d' x ∂ν'

end ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureComparison
