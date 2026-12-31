import ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.Factorisation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestSpectralIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt

theorem whittakerCoeff_smul₃ {k : Fld} [NumberField k] {r : ℕ} (Z : Fix k r) (l : ℂ) (w : RamanujanSelberg.G k r → ℂ) (x : RamanujanSelberg.G k r) :
    Z.WhittakerCoefficientAt (l • w) x = l * Z.WhittakerCoefficientAt w x := by
  unfold Fix.WhittakerCoefficientAt
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul l _

theorem infiniteComponent_one {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (w : InfinitePlace k) : cI w (1 : RamanujanSelberg.G k N) = 1 := by
  unfold cI
  simp only [Units.val_one]
  exact Matrix.map_one _ (by show (InfinitePlace.Completion.extensionEmbedding w) 0 = 0; exact map_zero _)
    (by show (InfinitePlace.Completion.extensionEmbedding w) 1 = 1; exact map_one _)

end ArtinGaloisProofs.MeanTestSpectralIdentity
