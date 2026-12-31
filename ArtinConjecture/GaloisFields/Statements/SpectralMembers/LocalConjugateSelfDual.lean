import ArtinConjecture.GaloisFields.Statements.SpectralMembers.ComponentsAtRamifiedPlaces
import ArtinConjecture.GaloisFields.Statements.ConverseTheorem.DensityFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalConjSelfDuality
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

def LocalConjSelfDual : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k)
  (σ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (σb σb' : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) f.n),
  ArtinGalois.Aut.Polarised f → conjOf w ≠ w → ArtinGalois.Aut.Loc w f.φ σ → ArtinGalois.Aut.Loc (conjOf w) f.φ σb → σ.IsDual τ →
  ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport σb' τ → LocalCorrespondence.Irr.Iso σb σb'

end ArtinGalois.AutomorphicHeckeAnalysis.LocalConjSelfDuality
