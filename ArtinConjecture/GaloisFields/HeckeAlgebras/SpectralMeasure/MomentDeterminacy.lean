import ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.Support
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

section sw
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)}

instance cpt : CompactSpace (SpectralCarrier Sg r) := isCompact_iff_compactSpace.1 (isCompact_spectralCarrier Sg)

end sw

end ArtinGaloisProofs.HeckeSpectralMeasurePair
