import Mathlib
import AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Filter
namespace PadicSections.G.SectionDatumSenTheory
section D
def Big (l : ℕ) (C : Type) [NormedField C] : Prop :=
  IsUltrametricDist C ∧ CompleteSpace C ∧ IsAlgClosed C ∧ ‖(l : C)‖ = (l : ℝ)⁻¹
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C] {B : Type} [Field B]
structure IsTiltOf (O : ValuationSubring B) (sh : B →*₀ C) (θ : WittVector l O →+* C) : Prop where
  mem : ∀ a, a ∈ O ↔ ‖sh a‖ ≤ 1
  th : (∀ a : O, θ (WittVector.teichmuller l a) = sh a) ∧ ∀ w, ‖θ w‖ ≤ 1
  perf : Function.Bijective fun a : B => a ^ l
  sys : ∀ ξ : ℕ → C, (∀ n, ξ (n + 1) ^ l = ξ n) → ∃! a : B, ∀ n b, b ^ l ^ n = a → sh b = ξ n
  act : ∀ γ : C ≃+* C, (∀ z, ‖γ z‖ = ‖z‖) → ∃ g : B ≃+* B, ∀ a, sh (g a) = γ (sh a)
variable {T : Type} [AddCommGroup T]
end D
def ExistsTilt₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C], Big l C →
  ∃ (B : Type) (_ : Field B) (_ : CharP B l) (O : ValuationSubring B) (sh : B →*₀ C) (θ : WittVector l O →+* C), IsTiltOf O sh θ
def TiltFirstProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B)
    (sh : B →*₀ C) (θ : WittVector l O →+* C), Big l C → IsTiltOf O sh θ →
  (∀ a b, ‖sh (a + b) - sh a - sh b‖ ≤ (l : ℝ)⁻¹ * max ‖sh a‖ ‖sh b‖) ∧ IsAlgClosed B
end PadicSections.G.SectionDatumSenTheory
