import Mathlib

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
abbrev PolynomialPowerSeries (A : Type) [CommRing A] : Type := PowerSeries (Polynomial A)
section
variable {k : Type} [Field k] (α β : k) {r s t : ℕ}
def cf (i n j : ℕ) (f : PolynomialPowerSeries k⟦X⟧) : k := coeff i ((coeff j f).coeff n)
def dw (f : PolynomialPowerSeries k⟦X⟧) : PolynomialPowerSeries k⟦X⟧ := mk fun j => (coeff j f).sum fun n a => .monomial n (derivative (R := k) a)
variable (μ : Fin r → k) (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (S : Submodule (PolynomialPowerSeries k⟦X⟧) (Fin r → PolynomialPowerSeries k⟦X⟧))
def HasWeightSigns : Prop := ∃ φ : k →+ ℝ, φ α < 0 ∧ (0 < φ β ∨ φ β < 0 ∧ (α = β ∨ φ α < φ β))
variable {Ω : Type} [Field Ω] [Algebra k Ω]
end
def ForallAlgClosedWeights (T : ∀ (k : Type) [Field k] (_ _ : k), ℕ → Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (α β : k) r, α ≠ 0 → T k α β r
def WeightSignsExist : Prop := ForallAlgClosedWeights fun _ _ α β _ => β ≠ 0 → (∀ q : ℚ, 0 ≤ q → α ≠ q * (β - α)) → HasWeightSigns α β
end ProPGrothendieck.SO.P
