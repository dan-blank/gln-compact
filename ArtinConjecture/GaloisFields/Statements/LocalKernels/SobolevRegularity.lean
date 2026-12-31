import ArtinConjecture.GaloisFields.Statements.LocalKernels.SliceRegularity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.BoundedSobolevRegularity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity

section glob
variable {k : Fld} [NumberField k] [IsCMField k]

def IsRegularPartBoundedSobolevOrder {r : ℕ} (Z : Fix k r) (M : ℝ) (Sg T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ) : Prop :=
  T ⊆ Sg ∧ Z.Unr Sg ∧ Measurable h₀ ∧
  (∀ j : ℕ, (j : ℝ) ≤ M → ∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h → ∃ L B, 0 < L ∧ 0 ≤ B ∧
    Z.InPoincareClosure Sg (Z.P fun g => h₀ g * h (prT T g)) ∧ Lev L (Z.P fun g => h₀ g * h (prT T g)) ∧
    Z.Sob j B (Z.P fun g => h₀ g * h (prT T g)) ∧
    ∀ g, IntegrableOn (fun u : AdelicUpperUnipotent k r => ∑' a : RationalGeneralLinear k r, ‖h₀ (u.1⁻¹ * a.1 * g) * h (prT T (u.1⁻¹ * a.1 * g))‖) Z.DU Z.μU ∧
      ∀ u : AdelicUpperUnipotent k r, Summable fun a : RationalGeneralLinear k r => ‖h₀ (u.1⁻¹ * a.1 * g) * h (prT T (u.1⁻¹ * a.1 * g))‖) ∧
  (∀ u : AdelicUpperUnipotent k r, (∀ w ∉ T, cpt w u.1 = 1) → (∀ i j, (u.1.val i j).1 = if i = j then 1 else 0) → ∀ g, h₀ (u.1 * g) = h₀ g)

end glob

end ArtinGalois.AutomorphicHeckeAnalysis.BoundedSobolevRegularity
