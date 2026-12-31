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
variable {Ω : Type} [Field Ω] [Algebra k Ω]
end
end ProPGrothendieck.SO.P
