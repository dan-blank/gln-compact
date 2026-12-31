import ArtinConjecture.GaloisFields.Statements.LocalKernels.SobolevRegularity
import ArtinConjecture.GaloisFields.Statements.LocalKernels.BoundedLocalFactor
import ArtinConjecture.GaloisFields.Statements.LocalKernels.SpectralKernel
import ArtinConjecture.GaloisFields.Statements.LocalKernels.IsometricFactorization
import ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalFormalSeries
import ArtinConjecture.GaloisFields.Statements.LocalKernels.LocallyConstantSlicePairing
import ArtinConjecture.GaloisFields.Statements.LocalKernels.AdelicToLocalBounds
import ArtinConjecture.GaloisFields.Statements.LocalKernels.TestDataBounded
import ArtinConjecture.GaloisFields.Statements.LocalKernels.MirabolicSubgroup
import ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalDataOfSums
import ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalAveraging
import ArtinConjecture.GaloisFields.Statements.LocalKernels.TotalVariation
import ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.WhittakerDensities
import ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralSteps
import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.SatakeNormalisation
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.L13
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical

def Sized {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {n : ℕ} (D : FiniteLocalData g n) : Prop :=
  ∃ (B : ℝ) (Lv : ℕ) (y : ℕ → ℝ), 1 ≤ B ∧ Size g D.Φ B Lv y
section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
  (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ)
def SizedLocalComparisonAtPlace (Mv : LocalMeanFamily T g n r) : Prop :=
  ∀ (P : Finset (places k).V) v (D D' : FiniteLocalData g n), Sized D → Sized D' → v ∈ P → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) →
    ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D' → HasLocalMean T g n r M v D → HasLocalMean T g n r M v D' →
    (∀ c, Continuous (Mv v D c) ∧ Continuous (Mv v D' c)) → ∀ Λ Λ' : ConfigurationMeasure k,
    IsLamP g _ r (S.Φa * D.Φ) M P Λ → IsLamP g _ r (S.Φa * D'.Φ) M P Λ' →
    ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
      ∫ t, F t * Mv v D' c t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Mv v D c t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1
end body
def SizedEpsilonComparison : Prop := ForLargeUniformSystems fun _ _ _ _ _ _ _ _ _ T gc g _ n O κ Tw S M r => SizedLocalComparisonAtPlace T gc g n O κ Tw S M r (MvC T g n r M)

section reg
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sv
set_option synthInstance.maxHeartbeats 400000
def SliceRegularitySizedData : Prop := ForLargeUniformSystems fun k _ _ _ _ _ _ _ _ _ _ g _ n _ _ _ S M r => ∀ D : FiniteLocalData g n, Sized D →
  ∀ (t : ValuationSlice k) (T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ) (H : GT T r → ℂ),
    ArtinGalois.SliceCentralCharacter.slice g (2 * n + 1) r (S.Φa * D.Φ) M t = (fun a => h₀ a * H (prT T a)) →
    (∀ w ∈ T, ∀ y a, h₀ (a * RamanujanSelberg.finitePlaceEmbedding w y) = h₀ a) → (∃ y, H y ≠ 0) → ∃ Sg, BoundedSobolevRegularity.IsRegularPartBoundedSobolevOrder (g.Z r) M Sg T h₀
end reg

open ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor
end ArtinGalois.AutomorphicHeckeAnalysis.L13
