import ArtinConjecture.GaloisFields.Statements.MassFormula.SpectralMass
import ArtinConjecture.GaloisFields.Statements.ThetaSystems.FiniteCentralCharacter
import ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.MeasurableDensities
import ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MeanLocalContinuation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicAnalyticInputs
structure LocalWhittakerBounds₂ : Prop where
  deep : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitDeepPlaceWhittakerBound (F := F) (k := k)
  fix : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitFixedPlaceWhittakerVectors (F := F) (k := k)
  b : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitWhittakerProductFormula (F := F) (k := k)
  outS : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitUnramifiedWhittakerValue (F := F) (k := k)
  outI : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => InertUnramifiedWhittakerValue (F := F) (k := k)
  inf : ArchimedeanTestFunctionExists
  l5 : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => FlickerGammaFactorExists (F := F) (k := k)
  l5s : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitFlickerGammaFactorExists (F := F) (k := k)
end ArtinGalois.BaseChangeLemmaOfInputs
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses
def Lift' : Prop := ArtinGalois.PW.MemShape → In → Tree → SatakeG → LocalWhittakerBounds₂ → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (n : ℕ) (Tw : Tower2 k), 1 ≤ n → Tw.N = 2 * n + 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ i τ, ∃ π : Form k, Match T gc Tw n i τ π ∧ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 ≤ C * (W0 T Tw n gc).X i

def AsPos' : Prop := ArtinGalois.PW.MemShape → In → Tree → SatakeG → LocalWhittakerBounds₂ → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (n : ℕ) (Tw : Tower2 k), 1 ≤ n → Tw.N = 2 * n + 1 →
    ∀ i τ (π : Form k), Match T gc Tw n i τ π → ∃ x : ℝ, 0 < x ∧
      AsC (W0 T Tw n gc) (-1) π 0 = 0 ∧ deriv (AsC (W0 T Tw n gc) (-1) π) 0 = x

def LiftOfConductors : Prop := MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → SpanLoc → EllPar → SphericalCuspFormTranslate → IsArtinConductorExponent → WeilDeligneDictionary.Conductors → Lift'
end ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
