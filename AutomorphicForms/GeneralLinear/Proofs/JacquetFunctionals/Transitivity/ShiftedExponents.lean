import AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Transitivity.SuperdiagonalContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem exists_PBk_on_ball (k2 : St_k2) (F : ℂ → GL (Fin n) 𝕜 → ℂ) (hF : Hol F) (N : ℕ) (s₀ : ℂ) : ∃ B, ∀ s ∈ Metric.ball s₀ 1, PBk N (F s) B := by
  have hK : IsCompact (Metric.closedBall s₀ 1 ×ˢ {x : GL (Fin n) 𝕜 | IsUnitaryGL x}) := (isCompact_closedBall s₀ 1).prod (k2 𝕜 n).1
  have : ∀ w : List (Fin n × Fin n × Bool), ∃ C, ∀ p ∈ Metric.closedBall s₀ 1 ×ˢ {x : GL (Fin n) 𝕜 | IsUnitaryGL x}, ‖wordDerivative w (F p.1) p.2‖ ≤ C :=
    fun w => hK.exists_bound_of_continuousOn (hF w).2.continuousOn
  choose C hC using this
  have fin : {w : List (Fin n × Fin n × Bool) | w.length ≤ N}.Finite := List.finite_length_le _ _
  refine ⟨∑ w ∈ fin.toFinset, |C w|, fun s hs w hw x hx => ?_⟩
  refine le_trans (hC w (s, x) ⟨Metric.ball_subset_closedBall hs, hx⟩) (le_trans (le_abs_self _) ?_)
  exact Finset.single_le_sum (f := fun w => |C w|) (fun _ _ => abs_nonneg _) (fin.mem_toFinset.2 hw)

end GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
