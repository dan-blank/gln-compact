import Mathlib
import AnabelianGeometry.Foundations.Statements.SenTheory.Defs
noncomputable section
open Classical NumberField
namespace PadicSections.G.HenniartAlgebraicCharacters
open PadicSections.G.SectionDatumSenTheory
abbrev Qb := AlgebraicClosure ℚ
def IsIntegerWithBoundedConjugates (K : IntermediateField ℚ Qb) (t : ℝ) (a : Qb) : Prop := a ∈ K ∧ IsIntegral ℤ a ∧ ∀ σ : Qb →+* ℂ, ‖σ a‖ ≤ t
def HasShrinkingSteps {l d : ℕ} [Fact l.Prime] (c : ℕ) (F : (Fin d → ℕ) → ℂ_[l]) : Prop :=
  ∀ (i : Fin d) (n : ℕ) (x : Fin d → ℕ), ‖(fwdDiff (Pi.single i 1))^[n] F x‖ ≤ (l : ℝ) ^ ((c : ℤ) - n)
def M1 : Prop := ∀ (l d c B : ℕ) [Fact l.Prime] (F : (Fin d → ℕ) → ℂ_[l]), HasShrinkingSteps c F → (∀ x, (∀ i, x i < B) → F x = 0) →
  ∀ x, ‖F x‖ ≤ (l : ℝ) ^ ((c : ℤ) - B)
def M2 : Prop := ∀ (l d D : ℕ) [Fact l.Prime] (f : (Fin d → ℕ) → ℂ_[l]) (P : MvPolynomial (Option (Fin d)) ℤ), HasShrinkingSteps 0 f → (∀ i, P.degreeOf i < D) →
  HasShrinkingSteps D fun x => MvPolynomial.aeval (fun i => Option.elim i (f x) fun i => (x i : ℂ_[l])) P
def IsCongruenceCharacter {l : ℕ} [Fact l.Prime] {L : Type} [Field L] (N : ℕ) (f : 𝓞 L → ℂ_[l]) : Prop := (∀ ν μ, f (ν * μ) = f ν * f μ) ∧ f 1 = 1 ∧
  ∀ ε > (0 : ℝ), ∃ i : ℕ, ∀ ν μ, (N : 𝓞 L) ∣ ν - 1 → (N : 𝓞 L) ^ i ∣ ν - μ → ‖f ν - f μ‖ ≤ ε
end PadicSections.G.HenniartAlgebraicCharacters
