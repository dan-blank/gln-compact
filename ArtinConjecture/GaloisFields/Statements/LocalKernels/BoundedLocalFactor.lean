import ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardSystems
import ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.UnitaryCentralCharacter
import ArtinConjecture.GaloisFields.Statements.AdelicMeasures.AdelicFubini
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8
def Bdd {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {n : ℕ} (v : (places k).V) (D : FiniteLocalData g n) : Prop :=
  ∃ B : ℝ, ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → ‖if h : (places k).split v then D.Φs v h (cpt (g.Qs v h).w s).val
    else D.Φi v h (cpt (g.Qi v h).w s).val‖ ≤ B
def PerPlaceLocalIdentityUnitary : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  InertLocalIdentityUnitary G m r' ∧ SplitLocalIdentityUnitary G m r'
def MeanLimitOfUnitaryLocalIdentity : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → PerPlaceLocalIdentityUnitary → L6 → ArtinGalois.AutomorphicHeckeAnalysis.L6.MeanFactorsOverPlaces → ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalMeanContinuationBound → TrEx → TrMeas →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.AutomorphicHeckeAnalysis.L10.StandardSystemMeanProductLimit
end ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor
