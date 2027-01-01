import AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries
import AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowIntegral
import AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Unfolding
import AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.CharacterNorm
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.MatrixEntries
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentCoordinates
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.SmoothFunctions
import AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.Main
import AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Uniqueness.TranslatedFamilyContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionInStagesFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.CellWordDerivatives

variable {n₁ n₂ : ℕ}

theorem ctk (hl : ArchimedeanWhittaker.St_lam) (lst : JacquetFunctionals.ExponentListShiftRules) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (n : ℕ) (L : List CharacterEntry) :
    ∃ (N : ℕ) (C : ℝ), ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L, ∀ B, PBk N φ B → ‖lam μ 1 L φ‖ ≤ C * B := by
  have H := hl ℝ μ n 1 hμ one_ne_zero
  obtain ⟨N, C, h⟩ := H.cts L 0
  refine ⟨N, C, fun φ hφ B hB => ?_⟩
  have e : NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) (auxiliaryItem₄ L (0 : Fin n → ℂ)) = NormalisedPrincipalSeries L :=
    (lst n L 0 0 0 0).2.2.2.2.2.2 ℝ (auxiliaryItem₄ L (0 : Fin n → ℂ)) (fun i hi => by
      have := (lst n L 0 0 0 0).2.1 ⟨i, hi⟩
      simpa using this)
  rw [H.nrm L]
  exact h 0 (by simp) φ (by rw [e]; exact hφ) B hB

end GeneralLinearForms.Proofs₂.InductionInStagesFunctional
