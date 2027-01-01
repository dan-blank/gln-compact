import AutomorphicForms.GeneralLinear.GammaPoleCount.Statement
import AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Conclusions
import AutomorphicForms.GeneralLinear.AdditiveExponents.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_ends
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.TemperedEverywhere_ends

theorem mainR : ExactTransfers.SolubleTowerExactTransfer → BoundedCoefficients.St_Bd → GammaPoleCount.ExponentsAdditiveHalfIntegral → GammaPoleCount.St_R3 := fun pl bd ft h0 hA hL k _ _ hk =>
  have h := pl ⟨h0, hA, hL, ft.2 h0 hA hL, ft.1⟩ k hk
  ⟨h.1, bd.2.1 h0 hA k hk, h.2⟩

theorem mainW : LiftsWithoutProducts.WeakLiftInductionConsequencesHold → LiftsWithoutProducts.St_Thm → SelbergMembership.St_Sel → GammaPoleCount.ExponentsAdditiveHalfIntegral → GammaPoleCount.St_W2 := by
  intro wk thm sel ft h0 hW
  have hT : HalfIntegralExponents := ft.2 h0 (fun k K _ _ _ _ _ _ N S S' _ _ a b c d e => ((wk k K (hW k K).1 (hW k K).2).2 N S S' ⟨a, b, d⟩ ⟨a, c, e⟩).2)
    fun k K _ _ _ _ _ _ N S S' _ _ a b c d e => ((wk k K (hW k K).1 (hW k K).2).2 N S S' ⟨a, b, d⟩ ⟨a, c, e⟩).1
  obtain ⟨t1, t2⟩ := thm h0 hW
  exact ⟨fun k _ _ => ⟨(((t1 k).2.2 hT).2 ft.1).1, (t1 k).2.1, (sel h0 hT).2 hW k, (((t1 k).2.2 hT).2 ft.1).2⟩, fun k₀ _ _ h k _ _ => ⟨(t2 hT k₀ h k).1, (t2 hT k₀ h k).2 ft.1⟩⟩

end GeneralLinearForms.Proofs₂.GammaPoleCount_ends
