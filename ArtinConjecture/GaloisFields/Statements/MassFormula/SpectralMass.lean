import ArtinConjecture.GaloisFields.Statements.ConverseTheorem.Masses
import ArtinConjecture.GaloisFields.Statements.Slices.UniformOrderCentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def SchurS : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
  (Q : QS G) (m : ℕ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.SC → σ₁.IsDual σ₂ →
    (∃ ω : Q.x.Kˣ →* ℂˣ, σ₁.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1) →
    Q.Dist σ₁ σ₂ ∧ ∃ b : ℝ, 0 < b ∧ ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 → W₂ 1 = 1 →
      Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b ∧ ∀ b' : ℂ, Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b' → b' = b

def XSchur : Prop := SchurS
end ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
