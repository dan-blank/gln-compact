import ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
set_option autoImplicit false
open NumberField Filter MeasureTheory
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

theorem int_star {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) :
    ∫ x, star (f x) ∂μ = star (∫ x, f x ∂μ) := integral_conj

end ArtinGaloisProofs.HeckeSpectralMeasurePair
