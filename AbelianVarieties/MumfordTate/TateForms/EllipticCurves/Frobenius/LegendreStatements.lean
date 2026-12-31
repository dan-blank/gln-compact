import Mathlib

open Polynomial Matrix
noncomputable section
namespace MumfordTateTateForms.GP
variable {p : ℕ} [Fact p.Prime]
abbrev M2 (S : Type) := Matrix (Fin 2) (Fin 2) S

def Two (l : ℚ_[p]) (T : M2 ℚ_[p]) : Prop :=
  2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert l (Set.range (Function.uncurry T))))
def co : ℕ → M2 ℚ × M2 ℚ
  | 0 => (0, 1)
  | i + 1 => ((co i).2, (4 * (i + 1) : ℚ)⁻¹ • (!![1, 1; 1, -1] * (co i).2 + !![-1, 0; -1, 1] * (co i).1 +
      (6 * i : ℚ) • (co i).2 - (2 * (i - 1) : ℚ) • (co i).1))
def IsTrans (l : ℚ_[p]) (J : M2 ℚ_[p]) : Prop :=
  ∀ a b, HasSum (fun i => (((co i).2 a b : ℚ) : ℚ_[p]) * (l + 1) ^ i) (J a b)

def Transport : Prop := ∀ (p : ℕ) [Fact p.Prime] (l : ℚ_[p]), 5 ≤ p → ‖l + 1‖ < 1 → Transcendental ℚ l →
  ∃ J, IsTrans l J ∧ J.det = 1 ∧ Two l (J * !![1, 0; 0, -1] * J.adjugate)
end MumfordTateTateForms.GP
