import ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part22
import ArtinConjecture.GaloisFields.Statements.MassFormula.IntegrabilityFiniteVolume
import ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.Assembly
import ArtinConjecture.GaloisFields.MeasureTheory.WeilIntegration.Main
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PtR
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.Cd ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

def SameCen {k : Fld} [NumberField k] {N : ℕ} (φ ψ : RamanujanSelberg.G k N → ℂ) : Prop :=
  ∀ z : (RamanujanSelberg.Ad k)ˣ, ∃ c : ℂ, ∀ x, φ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * φ x ∧ ψ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * ψ x

def PeterssonNormNeZero : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (φ : RamanujanSelberg.G k N → ℂ), 0 < N →
  RamanujanSelberg.IsCuspForm φ → peterssonProduct g φ φ ≠ 0

def PeriodSlabVanishing : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (d : UnfoldingMeasureData g N) (ψ : RamanujanSelberg.G k N → ℂ),
  0 < N → d.IsAdmissibleMeasureData → RamanujanSelberg.IsCuspForm ψ → (∀ y, ¬ Per g.c N fun x => ψ (x * y)) →
  ∀ y (a b : ℝ), 0 < a → ∫ h in d.DF ∩ {h | a ≤ ab h ∧ ab h ≤ b}, ψ (h * y) ∂d.μF = 0

def UnfoldedIntegralVanishing : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ∀ (k : Fld) [NumberField k] [IsCMField k]
  (g : GlobalChoices k) (N : ℕ) (d : UnfoldingMeasureData g N) (Φ ψ : RamanujanSelberg.G k N → ℂ), 0 < N → d.IsAdmissibleMeasureData →
  (∀ s (z : kˣ), z.val * IsCMField.complexConj k z.val = 1 → g.InAdelicSymmetricSpace s →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s) →
  (∀ s : g.RationalSymmetricSpaceModCenter N, Continuous fun y => Φ (g.act s.out.1.1 y)) →
  ∫⁻ x in (g.Z N).D ∩ determinantSlab₂, ∑' s : g.RationalSymmetricSpaceModCenter N, ‖Φ (g.act s.out.1.1 x)‖ₑ ∂(g.Z N).μ < ⊤ →
  Continuous ψ → (∀ γ ∈ RationalGeneralLinear k N, ∀ x, ψ (γ * x) = ψ x) → (∃ C, ∀ x, ‖ψ x‖ ≤ C) →
  (∀ y (a b : ℝ), 0 < a → ∫ h in d.DF ∩ {h | a ≤ ab h ∧ ab h ≤ b}, ψ (h * y) ∂d.μF = 0) →
  unfoldedIntegral d Φ ψ = 0

end ArtinGalois.AutomorphicHeckeAnalysis.PtR
