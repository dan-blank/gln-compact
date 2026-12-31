import ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalHypotheses
import ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodHypotheses
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.CasselmanShalikaIntegralInputs

def CauchyTr : Prop := ∀ (m : ℕ) (x y : Fin (m + 1) → ℂ), (∀ i j, ‖x i * y j‖ < 1) →
  HasSum (fun l : {l : Fin (m + 1) → ℕ // Antitone l ∧ l (Fin.last m) = 0} =>
      ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur (fun i => (l.1 i : ℤ)) x * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur (fun i => (l.1 i : ℤ)) y)
    ((1 - (∏ i, x i) * ∏ i, y i) * ∏ i, ∏ j, (1 - x i * y j)⁻¹)

end ArtinGalois.AutomorphicHeckeAnalysis.CasselmanShalikaIntegralInputs
