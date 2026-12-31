import Mathlib

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
abbrev PolynomialPowerSeries (A : Type) [CommRing A] : Type := PowerSeries (Polynomial A)
def mp {A A' : Type} [CommRing A] [CommRing A'] (j : A →+* A') : PolynomialPowerSeries A →+* PolynomialPowerSeries A' := PowerSeries.map (Polynomial.mapRingHom j)
def WeightedDerivative {A : Type} [CommRing A] (β : A) (f : PolynomialPowerSeries A) : PolynomialPowerSeries A := mk fun j => (j * β) • coeff j f + (coeff j f).derivative
section
variable {k : Type} [Field k] (α β : k) {r s t : ℕ}
def cf (i n j : ℕ) (f : PolynomialPowerSeries k⟦X⟧) : k := coeff i ((coeff j f).coeff n)
def dw (f : PolynomialPowerSeries k⟦X⟧) : PolynomialPowerSeries k⟦X⟧ := mk fun j => (coeff j f).sum fun n a => .monomial n (derivative (R := k) a)
def D0 (f : PolynomialPowerSeries k⟦X⟧) : PolynomialPowerSeries k⟦X⟧ := WeightedDerivative (C β) f + C (.C (C α * X)) * dw f
def HasOrderAtLeast (n : ℕ) (f : PolynomialPowerSeries k⟦X⟧) : Prop := ∀ i m j, i + j < n → cf i m j f = 0
def Tm (κ : k) (μ : Fin r → k) (ν : Fin s → k) (B : Matrix (Fin r) (Fin s) (PolynomialPowerSeries k⟦X⟧)) : Matrix (Fin r) (Fin s) (PolynomialPowerSeries k⟦X⟧) := of fun a b => D0 α β (B a b) + (μ a - ν b - κ) • B a b
variable (μ : Fin r → k) (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (S : Submodule (PolynomialPowerSeries k⟦X⟧) (Fin r → PolynomialPowerSeries k⟦X⟧))
def IsSaturatedStable : Prop := ∀ x, (∀ f : PolynomialPowerSeries k⟦X⟧, f ≠ 0 → f • x ∈ S → x ∈ S) ∧ (x ∈ S → (fun a => D0 α β (x a) + μ a • x a) ∈ S)
def de (j : ℕ) (x : Fin r → PolynomialPowerSeries k⟦X⟧) : Fin r → PolynomialPowerSeries k⟦X⟧ := (Tm α β (β - α) μ μ)^[j] B *ᵥ x + if j = 0 then fun a => X * dw (x a) else 0
def HasWeightSigns : Prop := ∃ φ : k →+ ℝ, φ α < 0 ∧ (0 < φ β ∨ φ β < 0 ∧ (α = β ∨ φ α < φ β))
variable {Ω : Type} [Field Ω] [Algebra k Ω]
end
def ForallAlgClosedWeights (T : ∀ (k : Type) [Field k] (_ _ : k), ℕ → Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (α β : k) r, α ≠ 0 → T k α β r
def WeightSignsExist : Prop := ForallAlgClosedWeights fun _ _ α β _ => β ≠ 0 → (∀ q : ℚ, 0 ≤ q → α ≠ q * (β - α)) → HasWeightSigns α β
end ProPGrothendieck.SO.P
