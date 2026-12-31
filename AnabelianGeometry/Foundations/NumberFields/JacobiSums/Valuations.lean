import AnabelianGeometry.Foundations.NumberFields.JacobiSums.Part01

noncomputable section

namespace PadicSections
namespace G
namespace BrumerPadicLogarithms

open Classical Filter NumberField

def ForAlgClosedCharOneModFour (X : ∀ (p : ℕ) (k : Type) [Field k], Prop) : Prop := ∀ (p : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → p % 4 = 1 → X p k
def rq {k : Type} [Field k] (Q : ℕ) (y : k) : ℤ := if y = 0 then 0 else if y ^ ((Q - 1) / 2) = 1 then 1 else -1
def JacobiSumElement (k : Type) [Field k] (Q : ℕ) : MonoidAlgebra ℤ kˣ := ∑ᶠ u ∈ {u : kˣ | u ^ Q = u}, MonoidAlgebra.single u (rq Q (1 - (u : k)))
def CoeffSumOverRoots {k : Type} [Field k] (κ : ℕ) (a : k) (Λ : MonoidAlgebra ℤ kˣ) : ℤ := ∑ᶠ z ∈ {z : kˣ | (z : k) ^ κ = a}, Λ.coeff z
def Lev {k : Type} [Field k] (p n : ℕ) (i θ : k) : Prop := ∃ (g : k → k) (r : k → ℕ), (∀ ζ, ζ ^ 2 ^ n = i → g ζ ^ 2 ^ (n + 2) * (1 - ζ) = 1 - ζ * θ ∧ g ζ ^ p = (ζ ^ p) ^ r ζ * g (ζ ^ p)) ∧
  2 ^ (n + 2) ∣ ∑ᶠ ζ ∈ {ζ : k | ζ ^ 2 ^ n = i}, r ζ
def F1 : Prop := ForAlgClosedCharOneModFour fun p k _ => ∀ (f n j : ℕ) (ind : k → ZMod n), 1 ≤ f → n ∣ 2 ^ (j + 1) → (∀ x y : k, x ≠ 0 → y ≠ 0 → x ^ p ^ f = x → y ^ p ^ f = y → ind (x * y) = ind x + ind y) →
  ∃ Λ : MonoidAlgebra ℤ kˣ, JacobiSumElement k (p ^ f) ^ 2 ^ (j + 1) = 1 + 2 ^ (j + 1) • Λ ∧ ∀ x : kˣ, Λ.coeff (x ^ p) = Λ.coeff x ∧ (x ^ p ^ f = x → rq (p ^ f) (x : k) = -1 → 2 * (ind x * (Λ.coeff x : ZMod n) - 2 * ind (1 - x) + ind x) = 0)
def F2 : Prop := ForAlgClosedCharOneModFour fun p k _ => ∀ f : ℕ, 1 ≤ f → MonoidAlgebra.mapDomain (fun u : kˣ => u ^ (p ^ f + 1)) (JacobiSumElement k (p ^ (2 * f))) = -(JacobiSumElement k (p ^ f) ^ 2 : MonoidAlgebra ℤ kˣ)
def JacobiPowersTwoAdicCongruent (p : ℕ) {k : Type} [Field k] (κ : ℕ) (a b : k) : Prop := ∀ n : ℕ, ∀ᶠ j : ℕ in atTop, (2 : ℤ) ^ (n + j) ∣ CoeffSumOverRoots κ a (JacobiSumElement k p ^ 2 ^ j) - CoeffSumOverRoots κ b (JacobiSumElement k p ^ 2 ^ j)
def B0 : Prop := ForCompleteUltrametricFields fun p Ω _ => ∀ u : Ω, ‖u - 1‖ < 1 → ∃ x, IsPadicLogLimit p u x
def F4 : Prop := ForAlgClosedCharOneModFour fun p k _ => ∀ (κ m : ℕ) (a b : k), p = 4 * κ * m + 1 → a ^ (2 * m) = -1 → b ^ (2 * m) = -1 → JacobiPowersTwoAdicCongruent p κ a b → a = b
end BrumerPadicLogarithms
end G
end PadicSections
